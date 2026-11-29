"""Scan the pinned Formal Conjectures snapshot for research-open statements.

The T1--T4 score is a reproducible surface-syntax estimate of formalisation
friction. It is not a measure of mathematical difficulty or solvability.
Only declarations directly tagged ``category research open`` are candidates.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import random
import re
import subprocess
import sys
from pathlib import Path
from typing import Any


PINNED_REVISION = "ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8"
PACKAGE_ROOT = Path(__file__).resolve().parent.parent
_SIBLING_SOURCE = PACKAGE_ROOT.parent / "formal-conjectures"
_RUNTIME_SOURCE = PACKAGE_ROOT.parent / "gacha-runtime" / "upstream"
DEFAULT_SOURCE = Path(os.environ.get("GACHA_UPSTREAM") or (
    _SIBLING_SOURCE if _SIBLING_SOURCE.is_dir() or not _RUNTIME_SOURCE.is_dir() else _RUNTIME_SOURCE
))
DEFAULT_HISTORY = Path(__file__).resolve().parent / "scout_draw_history.json"

_NAME_SEGMENT = r"(?:[A-Za-z_][\w'!?₀-₉]*|«[^»]+»|[0-9]+)"
_IDENT = re.compile(_NAME_SEGMENT + r"(?:\." + _NAME_SEGMENT + r")*")
_DECLARATION = re.compile(r"\b(theorem|lemma)\s+(" + _IDENT.pattern + r")", re.UNICODE)
_ANY_DECLARATION = re.compile(r"\b(theorem|lemma|def|abbrev|opaque)\s+(" + _IDENT.pattern + r")", re.UNICODE)


def _mask_comments_and_strings(text: str) -> str:
    """Replace Lean comments and string contents with spaces, preserving offsets."""
    out = list(text)
    i = 0
    depth = 0
    in_string = False
    line_comment = False
    while i < len(text):
        if line_comment:
            if text[i] == "\n":
                line_comment = False
            else:
                out[i] = " "
            i += 1
            continue
        if depth:
            if text.startswith("/-", i):
                out[i : i + 2] = "  "
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                out[i : i + 2] = "  "
                depth -= 1
                i += 2
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            continue
        if in_string:
            if text[i] == "\\":
                out[i] = " "
                if i + 1 < len(text):
                    out[i + 1] = " "
                i += 2
            elif text[i] == '"':
                out[i] = " "
                in_string = False
                i += 1
            else:
                if text[i] != "\n":
                    out[i] = " "
                i += 1
            continue
        if text.startswith("--", i):
            out[i : i + 2] = "  "
            line_comment = True
            i += 2
        elif text.startswith("/-", i):
            out[i : i + 2] = "  "
            depth = 1
            i += 2
        elif text[i] == '"':
            out[i] = " "
            in_string = True
            i += 1
        else:
            i += 1
    return "".join(out)


def _formal_root(source: Path) -> tuple[Path, Path]:
    source = source.expanduser().resolve()
    if not source.is_dir():
        raise FileNotFoundError(f"Formal Conjectures source directory not found: {source}")
    if (source / "FormalConjectures").is_dir():
        return source, source / "FormalConjectures"
    if source.name == "FormalConjectures":
        return source.parent, source
    return source.parent, source


def _tracked_lean_files(repo_root: Path, formal_root: Path) -> list[Path] | None:
    """Return tracked Lean files, excluding untracked scratch under the source tree."""
    try:
        relative_root = formal_root.resolve().relative_to(repo_root.resolve()).as_posix()
        result = subprocess.run(
            ["git", "-C", str(repo_root), "ls-files", "-z", "--", relative_root],
            check=True,
            capture_output=True,
            timeout=10,
        )
    except (OSError, subprocess.SubprocessError, ValueError):
        return None
    paths = [repo_root / item for item in result.stdout.decode("utf-8").split("\0") if item]
    files = sorted(path for path in paths if path.suffix == ".lean")
    return files or None


def _revision(repo_root: Path, formal_root: Path, files: list[Path]) -> tuple[str, str, bool]:
    """Return an auditable snapshot label, base commit, and dirty flag."""
    try:
        result = subprocess.run(
            ["git", "-C", str(repo_root), "rev-parse", "HEAD"],
            check=True,
            capture_output=True,
            text=True,
            timeout=10,
        )
        base_revision = result.stdout.strip()
    except (OSError, subprocess.SubprocessError):
        base_revision = ""
    if base_revision:
        if repo_root.resolve() == DEFAULT_SOURCE.resolve() and base_revision != PINNED_REVISION:
            raise ValueError(
                f"Expected pinned snapshot {PINNED_REVISION}, found {base_revision} at {repo_root}"
            )
        relative_root = formal_root.resolve().relative_to(repo_root.resolve()).as_posix()
        try:
            status = subprocess.run(
                ["git", "-C", str(repo_root), "status", "--porcelain", "--untracked-files=no", "--",
                 relative_root],
                check=True,
                capture_output=True,
                text=True,
                timeout=10,
            ).stdout.splitlines()
        except (OSError, subprocess.SubprocessError):
            status = []
        dirty = any(line[3:].replace("\\", "/").endswith(".lean") for line in status if len(line) >= 4)
        if not dirty:
            return base_revision, base_revision, False
        digest = hashlib.sha256()
        for path in files:
            digest.update(path.relative_to(repo_root).as_posix().encode("utf-8"))
            digest.update(b"\0")
            if path.exists():
                digest.update(path.read_bytes())
            else:
                digest.update(b"<deleted>")
            digest.update(b"\0")
        fingerprint = digest.hexdigest()
        return f"{base_revision}+worktree:{fingerprint}", base_revision, True

    digest = hashlib.sha256()
    for path in files:
        digest.update(path.relative_to(formal_root).as_posix().encode("utf-8"))
        digest.update(b"\0")
        if path.exists():
            digest.update(path.read_bytes())
        else:
            digest.update(b"<deleted>")
        digest.update(b"\0")
    fingerprint = "sha256:" + digest.hexdigest()
    return fingerprint, fingerprint, False


def _namespace_at(masked: str, offset: int) -> str:
    """Track namespace/section scopes using Lean command lines before offset."""
    stack: list[tuple[str, str]] = []
    prefix: list[str] = []
    for line in masked[:offset].splitlines():
        stripped = line.strip()
        ns = re.match(r"namespace\s+(" + _IDENT.pattern + r")\b", stripped)
        if ns:
            declared = ns.group(1)
            full = ".".join(prefix + declared.split("."))
            stack.append(("namespace", full))
            prefix = full.split(".")
            continue
        section = re.match(r"section(?:\s+([A-Za-z_][A-Za-z0-9_']*))?\s*$", stripped)
        if section:
            stack.append(("section", section.group(1) or ""))
            continue
        ending = re.match(r"end(?:\s+([^\s]+))?\s*$", stripped)
        if ending and stack:
            label = (ending.group(1) or "").strip()
            kind, name = stack[-1]
            if not label or kind == "section" or label == name or label == name.split(".")[-1]:
                stack.pop()
                prefix = next(
                    (item[1].split(".") for item in reversed(stack) if item[0] == "namespace"),
                    [],
                )
    return ".".join(prefix)


def _attribute_blocks(masked: str):
    i = 0
    while True:
        start = masked.find("@[", i)
        if start < 0:
            return
        depth = 1
        j = start + 2
        while j < len(masked) and depth:
            if masked[j] == "[":
                depth += 1
            elif masked[j] == "]":
                depth -= 1
            j += 1
        if depth == 0:
            yield start, j
            i = j
        else:
            return


def _next_declaration(masked: str, position: int) -> tuple[re.Match[str], int] | None:
    i = position
    while True:
        while i < len(masked) and masked[i].isspace():
            i += 1
        if masked.startswith("@[", i):
            depth = 1
            i += 2
            while i < len(masked) and depth:
                if masked[i] == "[":
                    depth += 1
                elif masked[i] == "]":
                    depth -= 1
                i += 1
            continue
        match = _DECLARATION.match(masked, i)
        if match:
            return match, i
        return None


def _depth_step(char: str, depth: int) -> int:
    if char in "([{⦃⟨":
        return depth + 1
    if char in ")] }⦄⟩".replace(" ", ""):
        return max(0, depth - 1)
    return depth


def _extract_header(
    original: str, masked: str, declaration_start: int, declaration_end: int
) -> tuple[str, str, str]:
    """Extract type, complete header, and binder prefix or fail closed.

    The proof boundary must be a top-level ``:= by`` or ``:= sorry``. A colon in a
    binder and local ``let ... :=`` expressions therefore cannot truncate the
    statement. Ambiguous declaration syntax is rejected instead of scored.
    """
    depth = 0
    colon = None
    i = declaration_end
    while i < len(masked):
        char = masked[i]
        if depth == 0 and char == ":" and not masked.startswith(":=", i):
            colon = i
            break
        depth = _depth_step(char, depth)
        i += 1
    if colon is None:
        raise ValueError(f"No top-level type colon at offset {declaration_start}")

    proof_markers: list[tuple[int, int]] = []
    depth = 0
    i = colon + 1
    while i < len(masked):
        if depth == 0 and masked.startswith(":=", i):
            j = i + 2
            while j < len(masked) and masked[j].isspace():
                j += 1
            proof_token = next((token for token in ("by", "sorry") if masked.startswith(token, j)
                                and (j + len(token) == len(masked)
                                     or not (masked[j + len(token)].isalnum() or masked[j + len(token)] == "_"))), None)
            if proof_token:
                proof_markers.append((i, j + len(proof_token)))
                break
        depth = _depth_step(masked[i], depth)
        i += 1
    if not proof_markers:
        raise ValueError(
            f"No top-level ':= by' or ':= sorry' proof boundary at offset {declaration_start}"
        )
    proof_start, proof_end = proof_markers[0]
    if re.search(r"\blet\s+[A-Za-z_][A-Za-z0-9_']*\s*:=\s*(?:by|sorry)\b", masked[colon + 1 : proof_end]):
        raise ValueError(f"Ambiguous local 'let := proof' before proof boundary at offset {declaration_start}")
    statement = re.sub(r"\s+", " ", original[colon + 1 : proof_start]).strip()
    header = re.sub(r"\s+", " ", original[declaration_start:proof_end]).strip()
    binder_prefix = masked[declaration_end:colon]
    return statement, header, binder_prefix


def _assess(
    statement: str,
    binder_prefix: str = "",
    *,
    question_value: bool = False,
    answer_placeholder: bool = False,
) -> tuple[str, int, dict[str, Any]]:
    quantifiers = len(re.findall(r"[∀∃]", statement))
    binder_groups = sum(binder_prefix.count(char) for char in "({[⦃")
    logical = len(re.findall(r"[∧∨→↔¬]", statement))
    relations = len(re.findall(r"(?:=|≤|≥|<|>|∣|∈|∉|⊆|≠)", statement))
    operators = len(re.findall(r"[+*/^−-]", statement))
    high_friction = len(
        re.findall(
            r"\b(?:Infinite|Measurable|Differentiable|Integrable|Compact|Continuous|IsPrimePow|Subgroup|Hom|Category|Measure)\b",
            statement,
        )
    )
    length_units = len(statement) // 120
    penalties = {
        "quantifiers": 4 * quantifiers,
        "binder_groups": 2 * binder_groups,
        "logical_connectives": 2 * logical,
        "relations": relations,
        "arithmetic_operators": operators,
        "high_friction_names": 8 * high_friction,
        "statement_length": 2 * length_units,
        "question_value_target": 25 if question_value else 0,
        "unresolved_answer_placeholder": 30 if answer_placeholder else 0,
    }
    score = max(0, 100 - sum(penalties.values()))
    tier = "T1" if score >= 80 else "T2" if score >= 60 else "T3" if score >= 40 else "T4"
    details: dict[str, Any] = {
        "interpretation": "surface formalisation-friction estimate; not mathematical difficulty",
        "base_score": 100,
        "features": {
            "quantifier_count": quantifiers,
            "binder_group_count": binder_groups,
            "logical_connective_count": logical,
            "relation_count": relations,
            "arithmetic_operator_count": operators,
            "high_friction_name_count": high_friction,
            "statement_length_chars": len(statement),
            "parameter_binder_count": binder_groups,
            "question_value_target": question_value,
            "unresolved_answer_placeholder": answer_placeholder,
        },
        "penalties": penalties,
        "tier_thresholds": {"T1": "80-100", "T2": "60-79", "T3": "40-59", "T4": "0-39"},
        "score_meaning": "higher means a shorter, syntactically simpler statement under this rubric",
    }
    return tier, score, details


def _answer_placeholder_names(masked: str) -> set[str]:
    """Find answer definitions whose own declaration body contains ``sorry``."""
    declarations = list(_ANY_DECLARATION.finditer(masked))
    placeholders: set[str] = set()
    for index, declaration in enumerate(declarations):
        if declaration.group(1) != "def" or not declaration.group(2).endswith(".answer"):
            continue
        end = declarations[index + 1].start() if index + 1 < len(declarations) else len(masked)
        body = masked[declaration.end() : end]
        if re.search(r":=\s*(?:by\s+)?sorry\b", body):
            placeholders.add(declaration.group(2))
    return placeholders


def scan(source: Path) -> list[dict[str, Any]]:
    """Return all declarations tagged exactly ``category research open``.

    ``source`` may be the repository root or its ``FormalConjectures`` folder.
    Each record preserves a repository-relative source path and snapshot revision.
    """
    repo_root, formal_root = _formal_root(Path(source))
    files = _tracked_lean_files(repo_root, formal_root)
    if files is None:
        files = sorted(formal_root.rglob("*.lean"))
    revision, base_revision, working_tree_dirty = _revision(repo_root, formal_root, files)
    records: list[dict[str, Any]] = []
    for file_path in files:
        if not file_path.is_file():
            continue
        original = file_path.read_text(encoding="utf-8")
        masked = _mask_comments_and_strings(original)
        placeholder_names = _answer_placeholder_names(masked)
        for attr_start, attr_end in _attribute_blocks(masked):
            attribute = masked[attr_start + 2 : attr_end - 1]
            if not re.search(r"\bcategory\s+research\s+open\b", attribute):
                continue
            found = _next_declaration(masked, attr_end)
            if found is None:
                continue
            declaration, declaration_start = found
            local_name = declaration.group(2)
            namespace = _namespace_at(masked, attr_start)
            full_name = ".".join(part for part in (namespace, local_name) if part)
            statement, header, binder_prefix = _extract_header(
                original, masked, declaration_start, declaration.end()
            )
            question_value = bool(re.search(r"\bquestion\s+value\b", attribute))
            answer_name = local_name + ".answer"
            answer_reference = bool(re.search(re.escape(answer_name) + r"\b", statement))
            answer_placeholder = answer_name in placeholder_names and answer_reference
            tier, score, score_details = _assess(
                statement,
                binder_prefix,
                question_value=question_value,
                answer_placeholder=answer_placeholder,
            )
            relative = "FormalConjectures/" + file_path.relative_to(formal_root).as_posix()
            line = original.count("\n", 0, declaration_start) + 1
            identifier = hashlib.sha256(
                f"{revision}\0{relative}\0{full_name}".encode("utf-8")
            ).hexdigest()[:20]
            records.append(
                {
                    "id": identifier,
                    "path": relative,
                    "name": full_name,
                    "original_name": local_name,
                    "namespace": namespace,
                    "line": line,
                    "revision": revision,
                    "base_revision": base_revision,
                    "working_tree_dirty": working_tree_dirty,
                    "category": "research open",
                    "question_value": question_value,
                    "answer_reference": answer_reference,
                    "answer_name": answer_name if answer_reference else None,
                    "answer_placeholder": answer_placeholder,
                    "statement": statement,
                    "declaration_header": header,
                    "tier": tier,
                    "score": score,
                    "score_details": score_details,
                }
            )
    return sorted(records, key=lambda item: (item["path"], item["line"], item["name"]))


def _selected_history_keys() -> set[tuple[str, str]]:
    """Read exact prior selections from the legacy draw receipts."""
    keys: set[tuple[str, str]] = set()
    for draw_file in (PACKAGE_ROOT / "attempts").glob("*/draw.json"):
        try:
            data = json.loads(draw_file.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            continue
        selected = data.get("selected")
        selected_mapped = False
        for candidate in data.get("candidates", []):
            if isinstance(candidate, dict):
                label = candidate.get("id") or candidate.get("name")
                path = candidate.get("path", "")
                name = candidate.get("name", "")
            elif isinstance(candidate, (list, tuple)) and len(candidate) >= 3:
                label, name, path = candidate[0], candidate[1], candidate[2]
            else:
                continue
            if selected == label:
                keys.add((str(path).replace("\\", "/"), str(name)))
                selected_mapped = True
        if isinstance(selected, str) and not selected_mapped:
            keys.add(("", selected))
    return keys


def _normalise_source_path(value: Any) -> str:
    text = str(value or "").replace("\\", "/")
    marker = "FormalConjectures/"
    if marker in text:
        return marker + text.split(marker, 1)[1]
    return text


def _portfolio_identities(portfolio_path: Path | None) -> tuple[set[str], set[str], set[str]]:
    """Return seen IDs, source paths, and names from a coordinator portfolio."""
    if portfolio_path is None:
        configured = os.environ.get("GACHA_PORTFOLIO_PATH")
        candidates = [Path(configured)] if configured else [
            PACKAGE_ROOT / "PORTFOLIO.json",
            PACKAGE_ROOT / "engine" / "PORTFOLIO.json",
        ]
        portfolio_path = next((path for path in candidates if path.is_file()), None)
    if portfolio_path is None or not portfolio_path.is_file():
        return set(), set(), set()
    try:
        portfolio = json.loads(portfolio_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"Cannot read coordinator portfolio {portfolio_path}: {exc}") from exc
    if isinstance(portfolio, dict) and "_state_shards" in portfolio:
        adapter_path = Path(__file__).with_name("state_shards.py")
        spec = importlib.util.spec_from_file_location("scout_state_shards", adapter_path)
        if spec is None or spec.loader is None:
            raise ValueError(f"Cannot load portfolio history adapter: {adapter_path}")
        adapter = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(adapter)
        portfolio = adapter.hydrate_portfolio(portfolio, portfolio_path)
    attempts = portfolio.get("attempts", {}) if isinstance(portfolio, dict) else {}
    if isinstance(attempts, list):
        rows = attempts
    elif isinstance(attempts, dict):
        rows = list(attempts.values())
    else:
        raise ValueError(f"Invalid coordinator portfolio attempts in {portfolio_path}")
    ids: set[str] = set()
    paths: set[str] = set()
    names: set[str] = set()
    for row in rows:
        if not isinstance(row, dict):
            continue
        if row.get("id"):
            ids.add(str(row["id"]))
        if row.get("name"):
            names.add(str(row["name"]))
        if row.get("path"):
            paths.add(_normalise_source_path(row["path"]))
        source = row.get("source", {})
        while isinstance(source, dict):
            if source.get("path"):
                paths.add(_normalise_source_path(source["path"]))
            if source.get("name"):
                names.add(str(source["name"]))
            if source.get("id"):
                ids.add(str(source["id"]))
            nested = source.get("finding")
            if not isinstance(nested, dict):
                break
            source = nested
    return ids, paths, names


def _attempted_source_paths(records: list[dict[str, Any]]) -> set[str]:
    """Recognize existing repository attempt folders as already explored sources."""
    attempts_root = PACKAGE_ROOT / "attempts"
    if not attempts_root.is_dir():
        return set()
    aliases = {"wowii-133": "graphconjecture133"}
    blocked: set[str] = set()
    folders: list[tuple[str, set[str]]] = []
    for folder in attempts_root.iterdir():
        if not folder.is_dir():
            continue
        folder_key = re.sub(r"[^a-z0-9]", "", folder.name.casefold())
        folder_key = aliases.get(folder.name.casefold(), folder_key)
        explicit_paths: set[str] = set()
        for report in folder.glob("REPORT.md"):
            try:
                text = report.read_text(encoding="utf-8")
            except OSError:
                continue
            for match in re.finditer(r"(?im)^\s*(?:Source|Upstream source|原题来源)\s*:\s*`?([^`\r\n]+)", text):
                explicit_paths.add(_normalise_source_path(match.group(1)))
        folders.append((folder_key, explicit_paths))
    for record in records:
        source_path = record["path"]
        stem_key = re.sub(r"[^a-z0-9]", "", Path(source_path).stem.casefold())
        namespace_key = re.sub(r"[^a-z0-9]", "", record["namespace"].casefold())
        name_key = re.sub(r"[^a-z0-9]", "", record["name"].casefold())
        for folder_key, explicit_paths in folders:
            if source_path in explicit_paths:
                blocked.add(source_path)
                break
            if (
                (len(stem_key) >= 8 and stem_key in folder_key)
                or (len(namespace_key) >= 8 and namespace_key in folder_key)
                or (len(name_key) >= 14 and name_key in folder_key)
            ):
                blocked.add(source_path)
                break
    return blocked


def _filter_seen(
    records: list[dict[str, Any]], portfolio_path: Path | None = None
) -> list[dict[str, Any]]:
    old_keys = _selected_history_keys()
    portfolio_ids, portfolio_paths, portfolio_names = _portfolio_identities(portfolio_path)
    attempted_paths = _attempted_source_paths(records)
    return [
        item
        for item in records
        if item["id"] not in portfolio_ids
        and item["name"] not in portfolio_names
        and item["path"] not in portfolio_paths
        and item["path"] not in attempted_paths
        and (item["path"], item["name"]) not in old_keys
        and ("", item["name"]) not in old_keys
    ]


def _load_history(history_path: Path) -> dict[str, Any]:
    if not history_path.exists():
        return {"format": 1, "draws": []}
    try:
        data = json.loads(history_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise ValueError(f"Cannot read draw history {history_path}: {exc}") from exc
    if not isinstance(data, dict) or not isinstance(data.get("draws"), list):
        raise ValueError(f"Invalid draw history format: {history_path}")
    return data


def draw_candidate(
    source: Path,
    seed: int,
    history_path: Path | None = None,
    portfolio_path: Path | None = None,
) -> dict[str, Any]:
    """Draw one reproducible, equally weighted candidate and persist its receipt.

    Existing selected declarations in ``attempts/*/draw.json`` and the persistent
    history file are excluded. Supplying the same seed and the same remaining
    pool produces the same selection.
    """
    history_path = (history_path or DEFAULT_HISTORY).expanduser().resolve()
    history = _load_history(history_path)
    historical_ids = {str(item.get("id")) for item in history["draws"] if isinstance(item, dict)}
    historical_paths = {
        _normalise_source_path(item.get("path", ""))
        for item in history["draws"]
        if isinstance(item, dict)
    }
    pool = [
        item
        for item in _filter_seen(scan(source), portfolio_path)
        if item["id"] not in historical_ids and item["path"] not in historical_paths
    ]
    if not pool:
        raise LookupError("No undrawn research-open declarations remain in this snapshot.")
    selected = random.Random(seed).choice(pool)
    receipt = dict(selected)
    receipt["seed"] = seed
    receipt["draw_number"] = len(history["draws"]) + 1
    history["format"] = 1
    history["draws"].append(receipt)
    history_path.parent.mkdir(parents=True, exist_ok=True)
    temp_path = history_path.with_suffix(history_path.suffix + ".tmp")
    temp_path.write_text(json.dumps(history, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    temp_path.replace(history_path)
    return receipt


def scan_for_coordinator(source: str | Path) -> list[dict[str, Any]]:
    """Coordinator adapter preserving all four tiers and provenance fields.

    Set ``GACHA_PORTFOLIO_PATH`` to the coordinator's authoritative portfolio
    path when its attempts should be excluded from the new scout snapshot.
    Existing portfolio and attempt sources are filtered as one source family.
    """
    records = _filter_seen(scan(Path(source)))
    compatible: list[dict[str, Any]] = []
    for item in records:
        compatible.append(
            {
                **item,
                "upstream_revision": item["revision"],
                "source": {
                    "path": item["path"],
                    "name": item["name"],
                    "revision": item["revision"],
                },
                "rationale": (
                    f"Exact research-open declaration from {item['path']} at "
                    f"{item['revision']}; "
                    f"{item.get('score_details', {}).get('interpretation', 'surface syntax assessment')}."
                ),
                "next_action": "Review the source statement and choose a proof or experiment direction.",
            }
        )
    return compatible


def _main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=DEFAULT_SOURCE)
    parser.add_argument("--draw", action="store_true", help="draw and persist one undrawn candidate")
    parser.add_argument("--seed", type=int, help="required deterministic seed when --draw is used")
    parser.add_argument("--limit", type=int, help="limit displayed records in scan mode")
    parser.add_argument("--history", type=Path, help="draw-history JSON path")
    args = parser.parse_args(argv)
    try:
        if args.draw:
            if args.seed is None:
                parser.error("--draw requires --seed for a reproducible draw")
            result = draw_candidate(args.source, args.seed, args.history)
            print(json.dumps(result, ensure_ascii=False, indent=2))
        else:
            records = scan(args.source)
            total = len(records)
            if args.limit is not None:
                records = records[: max(args.limit, 0)]
            print(json.dumps({"count": total, "records": records}, ensure_ascii=False, indent=2))
    except (FileNotFoundError, ValueError, LookupError) as exc:
        print(f"scout: {exc}", file=sys.stderr)
        return 2
    return 0


if __name__ == "__main__":
    raise SystemExit(_main())
