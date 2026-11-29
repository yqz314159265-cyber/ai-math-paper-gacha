"""Recompute immutable, claim-specific material for independent referee reviews."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import os
import re
import subprocess
import tomllib
from pathlib import Path
from typing import Any


ATTEMPT_ID = re.compile(r"^[A-Za-z0-9_-]+$")
MODULE_TOKEN = re.compile(r"(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*)(?:\.(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_']*))*")


def _canonical_json(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8") + b"\n"


def _portable_bytes(path: Path) -> bytes:
    raw = path.read_bytes()
    return raw.replace(b"\r\n", b"\n").replace(b"\r", b"\n")


def _file_digest(path: Path) -> str:
    return hashlib.sha256(_portable_bytes(path)).hexdigest()


def _rooted(root: Path, relative: str) -> Path:
    if not isinstance(relative, str) or not relative:
        raise ValueError("material path must be a nonempty root-relative string")
    path = (root / relative).resolve(strict=True)
    try:
        path.relative_to(root.resolve(strict=True))
    except ValueError as exc:
        raise ValueError(f"material path escapes project root: {relative}") from exc
    if not path.is_file():
        raise ValueError(f"material path is not a file: {relative}")
    return path


def _load_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"cannot read JSON material {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise ValueError(f"expected JSON object in {path}")
    return value


def _load_coordinator(root: Path):
    engine = root / "engine"
    path = engine / "coordinator.py"
    spec = importlib.util.spec_from_file_location("referee_material_coordinator", path)
    if spec is None or spec.loader is None:
        raise ValueError(f"cannot load coordinator state reader at {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def _upstream_for(root: Path) -> Path:
    configured = os.environ.get("GACHA_UPSTREAM")
    if configured:
        candidate = Path(configured).expanduser().resolve(strict=True)
        if not candidate.is_dir() or not (candidate / ".git").exists():
            raise ValueError("GACHA_UPSTREAM must name the pinned Formal Conjectures git checkout")
        return candidate
    candidates = (root.parent / "formal-conjectures", root.parent / "gacha-runtime" / "upstream")
    for candidate in candidates:
        if candidate.is_dir() and (candidate / ".git").exists():
            return candidate.resolve()
    raise ValueError("cannot locate the checked-out pinned Formal Conjectures source")


def _git_text(upstream: Path, *args: str) -> str:
    try:
        return subprocess.check_output(["git", "-C", str(upstream), *args],
                                       text=True, encoding="utf-8", stderr=subprocess.DEVNULL).strip()
    except (OSError, subprocess.CalledProcessError) as exc:
        raise ValueError("cannot verify the pinned source index against upstream git") from exc


def _source_identity(root: Path, claim_row: dict[str, Any], attempt_id: str,
                     state_revision: str) -> dict[str, Any]:
    source = claim_row.get("source")
    if not isinstance(source, dict):
        raise ValueError(f"claim {claim_row.get('id')} has no source object")
    name, source_path = source.get("name"), source.get("path")
    if not isinstance(name, str) or not name or not isinstance(source_path, str) or not source_path:
        raise ValueError("claim source name and path are required")
    source_lock = _load_json(root / "state" / "SOURCES.json")
    lock_rows = source_lock.get("attempts")
    locked = lock_rows.get(attempt_id) if isinstance(lock_rows, dict) else None
    if not isinstance(locked, dict):
        raise ValueError(f"source index has no entry for attempt {attempt_id}")
    if (source_lock.get("revision") != state_revision or locked.get("path") != source_path
            or locked.get("source_name") != name):
        raise ValueError(f"source index lock differs from claim {claim_row.get('id')}")
    upstream = _upstream_for(root)
    rel_source = Path(source_path)
    if rel_source.is_absolute() or ".." in rel_source.parts:
        raise ValueError("pinned source path must be a safe upstream-relative path")
    path = (upstream / rel_source).resolve(strict=True)
    try:
        path.relative_to(upstream)
    except ValueError as exc:
        raise ValueError("pinned source path escapes upstream checkout") from exc
    actual_revision = _git_text(upstream, "rev-parse", "HEAD")
    if actual_revision != state_revision:
        raise ValueError("checked-out source revision differs from portfolio pin")
    actual_blob = _git_text(upstream, "rev-parse", "--verify", f"{actual_revision}:{source_path}")
    if actual_blob != locked.get("git_blob"):
        raise ValueError(f"source index git blob differs for {source_path}")
    if not path.is_file():
        raise ValueError(f"pinned source is not a file: {source_path}")
    blob = subprocess.check_output(["git", "-C", str(upstream), "cat-file", "blob", actual_blob])
    raw = path.read_bytes()
    if raw != blob:
        raise ValueError(f"working source bytes differ from indexed Git blob: {source_path}")
    return {"pinned_revision": actual_revision, "source_sha256": hashlib.sha256(raw).hexdigest()}


def _strip_lean_comments(text: str) -> str:
    """Remove line and nested block comments while retaining strings/newlines."""
    out: list[str] = []
    i, depth, in_string, escaped = 0, 0, False, False
    while i < len(text):
        if depth:
            if text.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if in_string:
            out.append(text[i])
            if escaped:
                escaped = False
            elif text[i] == "\\":
                escaped = True
            elif text[i] == '"':
                in_string = False
            i += 1
            continue
        if text.startswith("--", i):
            while i < len(text) and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if text.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
            continue
        if text[i] == '"':
            in_string = True
        out.append(text[i])
        i += 1
    if depth:
        raise ValueError("unterminated Lean block comment in candidate import closure")
    return "".join(out)


def _module_roots(root: Path, lakefile: Path) -> list[Path]:
    try:
        data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    except (OSError, tomllib.TOMLDecodeError) as exc:
        raise ValueError(f"cannot parse Lake configuration {lakefile}: {exc}") from exc
    roots: set[Path] = {root}
    libs = data.get("lean_lib", [])
    if not isinstance(libs, list):
        raise ValueError("lakefile.toml lean_lib declarations are malformed")
    for lib in libs:
        if not isinstance(lib, dict):
            raise ValueError("lakefile.toml lean_lib declaration is malformed")
        src_dir = lib.get("srcDir", ".")
        if not isinstance(src_dir, str) or not src_dir:
            raise ValueError("lakefile.toml lean_lib srcDir is invalid")
        raw_path = root / src_dir
        if not raw_path.exists():
            continue
        path = raw_path.resolve(strict=True)
        try:
            path.relative_to(root.resolve(strict=True))
        except ValueError as exc:
            raise ValueError(f"Lean source directory escapes project root: {src_dir}") from exc
        if path.is_dir():
            roots.add(path)
    return sorted(roots, key=lambda p: (len(p.parts), p.as_posix()))


def _imports(path: Path) -> list[str]:
    text = _strip_lean_comments(path.read_text(encoding="utf-8"))
    result: list[str] = []
    for line in text.splitlines():
        match = re.match(r"^\s*(?:public\s+)?import\s+(.+?)\s*$", line)
        if not match:
            continue
        result.extend(MODULE_TOKEN.findall(match.group(1)))
    return result


def _local_import_closure(root: Path, start: Path, module_roots: list[Path]) -> list[Path]:
    seen: set[Path] = set()
    pending = [start.resolve(strict=True)]
    while pending:
        current = pending.pop()
        if current in seen:
            continue
        seen.add(current)
        for module in _imports(current):
            rel = Path(*module.split("."))
            matches: set[Path] = set()
            for source_root in module_roots:
                candidate = (source_root / rel).with_suffix(".lean")
                if candidate.is_file():
                    resolved = candidate.resolve(strict=True)
                    try:
                        resolved.relative_to(root)
                    except ValueError as exc:
                        raise ValueError(f"local Lean import escapes project root: {module}") from exc
                    matches.add(resolved)
            if len(matches) > 1:
                raise ValueError(f"ambiguous local Lean module import {module}: {sorted(map(str, matches))}")
            pending.extend(matches - seen)
    return sorted(seen, key=lambda p: p.relative_to(root).as_posix())


def _relative_digest_rows(root: Path, paths: list[Path]) -> list[dict[str, str]]:
    rows = [{"path": path.relative_to(root).as_posix(), "sha256": _file_digest(path)} for path in paths]
    return sorted(rows, key=lambda row: row["path"])


def _lake_build_projection(root: Path, lakefile: Path, lean_paths: list[Path]) -> dict[str, Any]:
    """Keep this claim's active Lake configuration, not unrelated targets."""
    data = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    libs = data.get("lean_lib", [])
    if not isinstance(libs, list):
        raise ValueError("lakefile.toml lean_lib declarations are malformed")
    active_dirs: set[str] = set()
    for lib in libs:
        if not isinstance(lib, dict):
            raise ValueError("lakefile.toml lean_lib declaration is malformed")
        src_dir = lib.get("srcDir", ".")
        if not isinstance(src_dir, str) or not src_dir:
            raise ValueError("lakefile.toml lean_lib srcDir is invalid")
        raw_root = root / src_dir
        if not raw_root.exists():
            continue
        source_root = raw_root.resolve(strict=True)
        try:
            source_root.relative_to(root.resolve(strict=True))
        except ValueError as exc:
            raise ValueError(f"Lean source directory escapes project root: {src_dir}") from exc
        if any(path.is_relative_to(source_root) for path in lean_paths):
            active_dirs.add(source_root.relative_to(root).as_posix())
    active_libs = []
    for lib in libs:
        src_dir = lib.get("srcDir", ".")
        raw_root = root / src_dir
        if not raw_root.exists():
            continue
        source_root = raw_root.resolve(strict=True)
        if source_root.relative_to(root.resolve(strict=True)).as_posix() in active_dirs:
            active_libs.append(lib)
    # `defaultTargets` controls the umbrella build, not this target's imports.
    global_config = {key: value for key, value in data.items() if key not in {"defaultTargets", "lean_lib"}}
    return {"global": global_config, "active_lean_libs": active_libs,
            "active_source_dirs": sorted(active_dirs)}


EVIDENCE_NAMES = {"verify.py", "verify_exact.py", "verify_family.py", "search.py",
                  "statement_bug.md", "license"}


def _claim_for_attempt(root: Path, attempt_id: str, state: dict[str, Any],
                       manifest: dict[str, Any], ledger: dict[str, Any]) -> tuple[dict[str, Any], dict[str, Any]]:
    attempt = state.get("attempts", {}).get(attempt_id)
    if not isinstance(attempt, dict):
        raise ValueError(f"unknown portfolio attempt: {attempt_id}")
    dispatches = ledger.get("reviewer_dispatches")
    if not isinstance(dispatches, list):
        raise ValueError("review dispatch ledger has no reviewer_dispatches list")
    matching = [row for row in dispatches if isinstance(row, dict) and row.get("attempt_id") == attempt_id]
    claim_ids = {row.get("claim_id") for row in matching}
    if not matching or len(claim_ids) != 1 or not all(isinstance(item, str) for item in claim_ids):
        raise ValueError(f"expected one consistent claim across referee dispatches for {attempt_id}")
    claim_id = next(iter(claim_ids))
    rows = manifest.get("claims")
    if not isinstance(rows, list):
        raise ValueError("claim manifest has no claims array")
    matches = [row for row in rows if isinstance(row, dict) and row.get("id") == claim_id]
    if len(matches) != 1:
        raise ValueError(f"expected exactly one claim manifest row for {claim_id}")
    row = matches[0]
    source, target = row.get("source"), row.get("target")
    if not isinstance(source, dict) or not isinstance(target, dict):
        raise ValueError(f"claim manifest row is incomplete: {claim_id}")
    attempt_source = attempt.get("source") if isinstance(attempt.get("source"), dict) else {}
    if (attempt.get("name") != source.get("name")
            or attempt.get("path", attempt_source.get("path")) != source.get("path")
            or attempt.get("evidence_ref") != target.get("file")):
        raise ValueError(f"portfolio attempt identity disagrees with claim row {claim_id}")
    if not all(isinstance(source.get(k), str) and source[k].strip() for k in ("name", "path", "statement")):
        raise ValueError(f"claim source proposition is incomplete: {claim_id}")
    claim = {"id": claim_id, "source_name": source["name"], "source_path": source["path"],
             "statement": source["statement"]}
    claim.update(_source_identity(root, row, attempt_id, state["upstream_revision"]))
    claim_row_path = f"engine/claims.json#{claim_id}"
    return claim, {"row": row, "row_path": claim_row_path, "attempt": attempt}


def load_material(root: Path, attempt_id: str) -> dict[str, Any]:
    """Compute the exact live claim and immutable material for one dispatched attempt."""
    root = Path(root).resolve(strict=True)
    if not isinstance(attempt_id, str) or not ATTEMPT_ID.fullmatch(attempt_id):
        raise ValueError("invalid attempt identifier")
    coordinator = _load_coordinator(root)
    state_path = root / "state" / "PORTFOLIO.json"
    state = coordinator.load_state(state_path)
    manifest = _load_json(root / "engine" / "claims.json")
    ledger = _load_json(root / "state" / "referee-dispatch" / "run-ledger.json")
    claim, context = _claim_for_attempt(root, attempt_id, state, manifest, ledger)
    target = context["attempt"].get("evidence_ref")
    candidate_path = _rooted(root, target)
    if candidate_path.suffix != ".lean":
        raise ValueError("claim target must be a Lean source file")

    lakefile = _rooted(root, "lakefile.toml")
    module_roots = _module_roots(root, lakefile)
    lean_paths = _local_import_closure(root, candidate_path, module_roots)
    candidate_lean = _relative_digest_rows(root, lean_paths)

    evidence_dir = (root / "attempts" / attempt_id).resolve(strict=True)
    # Reviewer-authored artifacts must never become their own evidence.  The
    # contributor REPORT is mutable prose; review.json is the material binding.
    mutable_names = {"report.md", "review.json"}
    evidence_files = [p.resolve(strict=True) for p in evidence_dir.rglob("*")
                      if p.is_file() and p.suffix != ".lean"
                      and p.name.casefold() in EVIDENCE_NAMES
                      and p.name.casefold() not in mutable_names
                      and "__pycache__" not in p.parts]
    manifest_path = evidence_dir / "review-inputs.json"
    if manifest_path.exists():
        manifest_path = _rooted(evidence_dir, "review-inputs.json")
        inputs = _load_json(manifest_path).get("files")
        if not isinstance(inputs, list) or not inputs:
            raise ValueError("review-inputs.json must list the submitted evidence files")
        for entry in inputs:
            if not isinstance(entry, str) or Path(entry).is_absolute() or ".." in Path(entry).parts:
                raise ValueError("review input must be relative to the attempt")
            path = _rooted(evidence_dir, entry)
            if path.name.casefold() in mutable_names | {"referee.md", "review-inputs.json"} or path.suffix.casefold() == ".lean":
                raise ValueError(f"review input is a review artifact or Lean source: {entry}")
            evidence_files.append(path)
        evidence_files.append(manifest_path)
    evidence_files = sorted(set(evidence_files), key=lambda path: path.relative_to(root).as_posix())
    if not evidence_files:
        raise ValueError(f"attempt {attempt_id} has no review evidence files")
    evidence = _relative_digest_rows(root, evidence_files)

    build_inputs: list[dict[str, str]] = []
    for required in ("lean-toolchain", "lake-manifest.json"):
        path = _rooted(root, required)
        build_inputs.append({"path": required, "sha256": _file_digest(path)})
    lake_projection = _lake_build_projection(root, lakefile, lean_paths)
    build_inputs.append({"path": "lakefile.toml#build-config",
                         "sha256": hashlib.sha256(_canonical_json(lake_projection)).hexdigest()})
    lakefile_lean = root / "lakefile.lean"
    if lakefile_lean.is_file():
        path = _rooted(root, "lakefile.lean")
        build_inputs.append({"path": "lakefile.lean", "sha256": _file_digest(path)})
    build_inputs.extend(candidate_lean)
    row_bytes = _canonical_json(context["row"])
    build_inputs.append({"path": context["row_path"], "sha256": hashlib.sha256(row_bytes).hexdigest()})
    build_inputs.sort(key=lambda row: row["path"])
    material: dict[str, Any] = {"candidate_lean": candidate_lean, "evidence": evidence,
                                "build_inputs": build_inputs}
    material["identity_sha256"] = hashlib.sha256(
        json.dumps(material, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    return {"claim": claim, "material": material}


def verify_material(root: Path, attempt_id: str, review: dict[str, Any]) -> dict[str, Any]:
    """Recompute and compare immutable claim/material fields; ignore reviewer judgments."""
    if not isinstance(review, dict):
        raise ValueError("review must be an object")
    expected = load_material(root, attempt_id)
    if review.get("claim") != expected["claim"]:
        raise ValueError("review claim identity differs from live manifest/source index")
    if review.get("material") != expected["material"]:
        raise ValueError("reviewed candidate, evidence, or build material differs from live files")
    return expected
