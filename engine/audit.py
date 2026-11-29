"""Multi-claim audit layered over the repository's full Lean audit.

Usage:
  python engine/audit.py --upstream PATH --manifest engine/claims.json

The JSON manifest has a pinned ``upstream_revision`` and a ``claims`` array.
Each claim has:

  {"id": "claim-id",
   "source": {"name": "Namespace.foo", "path": "...lean", "begin": "theorem foo : ",
              "statement": "... exact Lean proposition ...",
              "dependencies": [{"name": "Namespace.Def", "text": "... exact full declaration ..."}],
              "context": "... exact context text, when needed ..."},
   "target": {"file": "attempts/.../Target.lean", "module": "Gacha.Target",
              "name": "Namespace.result", "relation": "same",
              "classification": "solved"}}

``relation`` is ``same`` (target is a proof of the source proposition),
``negation`` (target is a proof of its negation), or ``lock`` (target is a
local proposition definition definitionally equal to the source proposition).
The source ``begin`` and ``statement`` strings must occur exactly once,
contiguously, in the pinned source file.  Dependencies lock full source
declarations, including definition bodies.
"""

from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tempfile
import tomllib
from dataclasses import dataclass
from collections import Counter
from pathlib import Path
from typing import Any


REVISION_RE = re.compile(r"^[0-9a-fA-F]{40,64}$")
LEAN_NAME_RE = re.compile(r"^(?:_root\.)?[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
IDENTIFIER = re.compile(r"^(?:«[^»]+»|[A-Za-z_][A-Za-z0-9_'!?]*|_[A-Za-z0-9_'!?]*)$")
TOKEN_RE = re.compile(r"«[^»\n]*»|[A-Za-z_][A-Za-z0-9_'!?]*|_[A-Za-z0-9_'!?]*|\d+|[^\s]")
DECL_KINDS = {"theorem", "lemma", "def", "abbrev", "opaque", "inductive", "structure", "class"}
GENERATIVE_COMMANDS = {"syntax", "macro", "macro_rules", "elab", "elab_rules", "declare_syntax_cat"}
CONTEXT_COMMANDS = {"section", "variable", "variables", "notation", "infix", "infixl", "infixr",
                    "prefix", "postfix", "open", "local"}


@dataclass(frozen=True)
class Token:
    text: str
    line: int
    column: int
    start: int
    end: int


def _load_core(root: Path):
    path = root / "scripts" / "audit.py"
    if not path.is_file():
        raise ValueError(f"missing existing full audit: {path}")
    spec = importlib.util.spec_from_file_location("gacha_existing_audit", path)
    if spec is None or spec.loader is None:
        raise ValueError(f"cannot load existing audit helpers from {path}")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def tokenize(clean_source: str) -> list[Token]:
    return [Token(m.group(), clean_source.count("\n", 0, m.start()) + 1,
                  m.start() - clean_source.rfind("\n", 0, m.start()) - 1,
                  m.start(), m.end()) for m in TOKEN_RE.finditer(clean_source)]


def _read_name(tokens: list[Token], i: int) -> tuple[str | None, int]:
    if i >= len(tokens):
        return None, i
    parts: list[str] = []
    if tokens[i].text == "_root_":
        parts.append("_root_")
        i += 1
        if i >= len(tokens) or tokens[i].text != ".":
            return None, i
        parts.append(".")
        i += 1
    if i >= len(tokens) or not IDENTIFIER.fullmatch(tokens[i].text):
        return None, i
    parts.append(tokens[i].text)
    i += 1
    while i + 1 < len(tokens) and tokens[i].text == "." and IDENTIFIER.fullmatch(tokens[i + 1].text):
        parts.extend((".", tokens[i + 1].text))
        i += 2
    return "".join(parts), i


def scan_declarations(core: Any, paths: list[Path], root: Path) -> tuple[list[dict[str, Any]], list[str]]:
    """Lexical declaration inventory, with namespaces and fail-closed macro checks."""
    declarations: list[dict[str, Any]] = []
    problems: list[str] = []
    for path in paths:
        clean = core.uncomment(path.read_text(encoding="utf-8"))
        tokens = tokenize(clean)
        by_line: dict[int, list[int]] = {}
        for i, token in enumerate(tokens):
            by_line.setdefault(token.line, []).append(i)

        scopes: list[tuple[str, str]] = []  # kind, namespace component (empty for section)
        namespace = ""
        line_namespace: dict[int, str] = {}
        for line_no in range(1, clean.count("\n") + 2):
            indices = by_line.get(line_no, [])
            if indices:
                first = tokens[indices[0]].text
                if first in GENERATIVE_COMMANDS:
                    problems.append(
                        f"{path.relative_to(root)}:{line_no}: generated declarations via `{first}` "
                        "are not covered by the source inventory"
                    )
                if first == "namespace":
                    new_name, _ = _read_name(tokens, indices[0] + 1)
                    if new_name is None:
                        problems.append(f"{path.relative_to(root)}:{line_no}: cannot parse namespace name")
                    else:
                        namespace = f"{namespace}.{new_name}" if namespace else new_name
                        scopes.append(("namespace", new_name))
                elif first == "section":
                    scopes.append(("section", ""))
                elif first == "end":
                    if scopes:
                        kind, _ = scopes.pop()
                        if kind == "namespace":
                            namespace = ".".join(
                                component for scope_kind, component in scopes
                                if scope_kind == "namespace"
                            )
            line_namespace[line_no] = namespace

        for i, token in enumerate(tokens):
            if token.text not in {"theorem", "lemma"}:
                continue
            name, _ = _read_name(tokens, i + 1)
            if name is None:
                problems.append(f"{path.relative_to(root)}:{token.line}: cannot parse {token.text} declaration name")
                continue
            previous_on_line = [tokens[j].text for j in by_line.get(token.line, []) if j < i]
            is_private = "private" in previous_on_line
            current_ns = line_namespace.get(token.line, "")
            if name.startswith("_root_."):
                qualified = name[len("_root_."):]
            elif current_ns:
                qualified = f"{current_ns}.{name}"
            else:
                qualified = name
            declarations.append({
                "name": qualified,
                "file": path,
                "line": token.line,
                "kind": token.text,
                "private": is_private,
            })
    names = [item["name"] for item in declarations if not item["private"]]
    for duplicate in sorted({name for name in names if names.count(name) > 1}):
        problems.append(f"duplicate theorem/lemma declaration: {duplicate}")
    if not declarations:
        problems.append("no theorem/lemma declarations found under attempts")
    return declarations, problems


def _safe_repo_path(value: str, what: str) -> str:
    path = Path(value)
    if path.is_absolute() or ".." in path.parts or not value or "\\" in value:
        raise ValueError(f"{what} must be a safe repository-relative POSIX path: {value!r}")
    return value


def _git_source(upstream: Path, revision: str, relpath: str) -> str:
    result = subprocess.run(
        ["git", "-C", str(upstream), "show", f"{revision}:{relpath}"],
        text=True, encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    if result.returncode:
        raise ValueError(f"cannot read pinned source {revision}:{relpath}: {result.stderr.strip()}")
    return result.stdout


def _check_exact_anchor(core: Any, source_text: str, begin: str, statement: str,
                        source_name: str, claim_id: str) -> tuple[int, str]:
    if not begin or not statement:
        raise ValueError(f"{claim_id}: source.begin and source.statement must be nonempty exact strings")
    if not begin.lstrip().startswith(("theorem ", "lemma ")):
        raise ValueError(f"{claim_id}: source.begin must start with the exact theorem/lemma header")
    combined = begin + statement
    if source_text.count(combined) != 1:
        raise ValueError(f"{claim_id}: exact source.begin + source.statement must occur exactly once")
    start = source_text.index(combined)
    clean = core.uncomment(source_text)
    if clean[start:start + len(combined)] != combined:
        raise ValueError(f"{claim_id}: source anchor occurs in a comment or string, not Lean code")
    # The header fragment must end at the type colon; this keeps statement parsing unambiguous.
    if not begin.rstrip().endswith(":"):
        raise ValueError(f"{claim_id}: source.begin must end immediately after the declaration type colon")
    declared_name, _ = _read_name(tokenize(core.uncomment(begin)), 1)
    if declared_name is None or source_name.split(".")[-1] != declared_name.split(".")[-1]:
        raise ValueError(f"{claim_id}: source.name does not match declaration name in source.begin")
    before_decl = core.uncomment(source_text[:start])
    namespace_parts: list[str] = []
    scopes: list[tuple[str, str]] = []
    for line in before_decl.splitlines():
        line_tokens = tokenize(line)
        if not line_tokens:
            continue
        if line_tokens[0].text == "namespace":
            n, _ = _read_name(line_tokens, 1)
            if n:
                namespace_parts.append(n)
                scopes.append(("namespace", n))
        elif line_tokens[0].text == "section":
            scopes.append(("section", ""))
        elif line_tokens[0].text == "end" and scopes:
            kind, _ = scopes.pop()
            if kind == "namespace" and namespace_parts:
                namespace_parts.pop()
    active_namespace = ".".join(namespace_parts)
    if declared_name.startswith("_root_."):
        actual_name = declared_name[len("_root_."):]
    else:
        actual_name = f"{active_namespace}.{declared_name}" if active_namespace else declared_name
    if source_name != actual_name:
        raise ValueError(f"{claim_id}: source.name {source_name} does not match source namespace/name {actual_name}")
    suffix = clean[start + len(combined):]
    if not re.match(r"\s*:=" , suffix):
        raise ValueError(f"{claim_id}: source.statement does not extend to the declaration's `:=` proof boundary")
    return start, combined


def _lock_dependencies(root: Path, upstream: Path, revision: str, source: dict[str, Any], claim_id: str) -> dict[str, dict[str, str]]:
    dependencies = source.get("dependencies", [])
    if not isinstance(dependencies, list):
        raise ValueError(f"{claim_id}: source.dependencies must be an array")
    locked: dict[str, dict[str, str]] = {}
    for dep in dependencies:
        if not isinstance(dep, dict) or not isinstance(dep.get("name"), str) or not isinstance(dep.get("text"), str):
            raise ValueError(f"{claim_id}: each source dependency needs string fields name and text")
        text = dep["text"]
        relpath = _safe_repo_path(dep.get("path", source["path"]), f"{claim_id} dependency path")
        dependency_source = _git_source(upstream, revision, relpath)
        if not text or dependency_source.count(text) != 1:
            raise ValueError(f"{claim_id}: dependency text for {dep['name']} must occur exactly once in source")
        dep_short_name = dep["name"].split(".")[-1]
        if not re.search(rf"(?<![A-Za-z0-9_']){re.escape(dep_short_name)}(?![A-Za-z0-9_'])", text):
            raise ValueError(f"{claim_id}: dependency text does not contain its declared name {dep['name']}")
        if re.search(r"\b(?:def|abbrev|opaque)\b", text) and ":=" not in text:
            raise ValueError(f"{claim_id}: dependency {dep['name']} must lock its definition body (include `:= ...`)")
        if dep["name"] in locked:
            raise ValueError(f"{claim_id}: duplicate source dependency lock {dep['name']}")
        target_name = dep.get("target_name", dep["name"])
        if not isinstance(target_name, str) or not LEAN_NAME_RE.fullmatch(target_name):
            raise ValueError(f"{claim_id}: dependency target_name must be a fully qualified Lean name")
        locked[dep["name"]] = {
            "text": text,
            "path": relpath,
            "sha256": hashlib.sha256(text.encode("utf-8")).hexdigest(),
            "target_name": target_name,
        }
        local_file = dep.get("target_file")
        if local_file is not None:
            local_file = _safe_repo_path(local_file, f"{claim_id} dependency target_file")
            local_path = root / local_file
            if not local_path.is_file() or local_path.read_text(encoding="utf-8").count(text) != 1:
                raise ValueError(
                    f"{claim_id}: local dependency {dep['name']} in {local_file} must exactly match its pinned source body"
                )
            locked[dep["name"]]["target_file"] = local_file
            locked[dep["name"]]["local_sha256"] = hashlib.sha256(text.encode("utf-8")).hexdigest()
    return locked


def _local_defs_before(core: Any, source_text: str, stop: int) -> set[str]:
    clean = core.uncomment(source_text[:stop])
    tokens = tokenize(clean)
    by_line: dict[int, list[int]] = {}
    for i, tok in enumerate(tokens):
        by_line.setdefault(tok.line, []).append(i)
    scopes: list[tuple[str, str]] = []
    namespace = ""
    line_namespace: dict[int, str] = {}
    for line_no in range(1, clean.count("\n") + 2):
        indices = by_line.get(line_no, [])
        if indices:
            first = tokens[indices[0]].text
            if first == "namespace":
                n, _ = _read_name(tokens, indices[0] + 1)
                if n:
                    namespace = f"{namespace}.{n}" if namespace else n
                    scopes.append(("namespace", n))
            elif first == "section":
                scopes.append(("section", ""))
            elif first == "end" and scopes:
                kind, _ = scopes.pop()
                if kind == "namespace":
                    namespace = ".".join(n for k, n in scopes if k == "namespace")
        line_namespace[line_no] = namespace
    result: set[str] = set()
    for i, tok in enumerate(tokens):
        if tok.text not in {"def", "abbrev", "opaque", "inductive", "structure"}:
            continue
        n, _ = _read_name(tokens, i + 1)
        if not n:
            continue
        if n.startswith("_root_."):
            result.add(n[len("_root_."):])
        else:
            ns = line_namespace.get(tok.line, "")
            result.add(f"{ns}.{n}" if ns else n)
    return result


def _mentioned_identifiers(core: Any, text: str) -> set[str]:
    return {tok.text for tok in tokenize(core.uncomment(text)) if IDENTIFIER.fullmatch(tok.text)}


def _check_dependency_closure(root: Path, upstream: Path, revision: str, core: Any,
                              source_text: str, source: dict[str, Any], begin_start: int,
                              locked: dict[str, dict[str, str]], claim_id: str) -> None:
    """Require exact locks for same-file definitions used by the proposition and locked bodies."""
    units: list[tuple[str, str, str, int]] = [
        (source["path"], source_text, source["statement"], begin_start)
    ]
    for name, dep in locked.items():
        dep_source = _git_source(upstream, revision, dep["path"])
        pos = dep_source.find(dep["text"])
        units.append((dep["path"], dep_source, dep["text"], pos))
    locked_names = set(locked)
    for relpath, unit_source, expression, pos in units:
        if pos < 0:
            continue
        local_names = _local_defs_before(core, unit_source, pos)
        mentioned = _mentioned_identifiers(core, expression)
        for local_name in local_names:
            short = local_name.split(".")[-1]
            if short in mentioned:
                if local_name not in locked_names:
                    raise ValueError(
                        f"{claim_id}: source text uses same-file definition {local_name} in {relpath}; "
                        "lock its full declaration and body in source.dependencies"
                    )
                if not locked[local_name].get("target_file"):
                    raise ValueError(
                        f"{claim_id}: dependency {local_name} is used by source text but has no target_file body lock"
                    )


def validate_context_lock(core: Any, source_text: str, source: dict[str, Any], begin_start: int, claim_id: str) -> bool:
    """Lock ambient context, excluding a local ``open ... in`` consumed earlier."""
    prefix = source_text[:begin_start]
    clean_prefix = core.uncomment(source_text)[:begin_start]
    open_in = re.compile(
        r"^\s*open\s+(?:scoped\s+)?[A-Za-z_][A-Za-z0-9_'.]*(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)*\s+in\s*$"
    )
    declaration = re.compile(
        r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma|def|abbrev|opaque|instance|example|structure|inductive|class|axiom)\b"
    )
    active = []
    lines = clean_prefix.splitlines(keepends=True)
    for index, line in enumerate(lines):
        plain = line.rstrip("\r\n")
        if open_in.fullmatch(plain):
            # `open ... in` affects one following command. Ignore it only if a
            # prior declaration in the prefix consumed that scope; otherwise
            # its target may be the audited declaration and we fail closed.
            consumed = any(declaration.match(candidate.rstrip("\r\n")) for candidate in lines[index + 1:])
            if not consumed:
                raise ValueError(
                    f"{claim_id}: local open-in scope may apply to the audited declaration; "
                    "this syntax is ambiguous for the source context lock"
                )
            continue
        if re.match(r"\s*(?:section|variables?|local|open|notation|infixl?|infixr|prefix|postfix)\b", plain):
            active.append(line)
    expected = "".join(active)
    context = source.get("context")
    if not expected:
        if context not in (None, ""):
            raise ValueError(f"{claim_id}: source.context is supplied but no active source context exists")
        return False
    if not isinstance(context, str) or context != expected or not context:
        raise ValueError(
            f"{claim_id}: source.context must exactly list all active section/variable/open/notation commands before source.begin"
        )
    return True


def validate_probe_prelude(source: dict[str, Any], claim_id: str) -> list[str]:
    """Allow only simple open commands copied exactly from the locked source context."""
    prelude = source.get("probe_prelude", [])
    if not isinstance(prelude, list) or any(not isinstance(command, str) for command in prelude):
        raise ValueError(f"{claim_id}: source.probe_prelude must be a list of exact open commands")
    context_lines = {line.rstrip("\r\n") for line in str(source.get("context", "")).splitlines(keepends=True)}
    open_command = re.compile(
        r"^\s*open(?:\s+scoped)?\s+[A-Za-z_][A-Za-z0-9_'.]*(?:\s+[A-Za-z_][A-Za-z0-9_'.]*)*\s*$"
    )
    if len(prelude) != len(set(prelude)):
        raise ValueError(f"{claim_id}: source.probe_prelude cannot repeat an open command")
    for command in prelude:
        if not open_command.fullmatch(command):
            raise ValueError(f"{claim_id}: source.probe_prelude permits only a single simple open command")
        if command not in context_lines:
            raise ValueError(f"{claim_id}: every source.probe_prelude command must occur exactly in locked source.context")
    return prelude


def _validate_manifest(root: Path, manifest_path: Path, upstream: Path, core: Any) -> tuple[dict[str, Any], list[dict[str, Any]], list[str]]:
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except Exception as exc:
        raise ValueError(f"cannot read manifest {manifest_path}: {exc}") from exc
    if not isinstance(manifest, dict):
        raise ValueError("manifest root must be a JSON object")
    revision = manifest.get("upstream_revision")
    if not isinstance(revision, str) or not REVISION_RE.fullmatch(revision):
        raise ValueError("manifest.upstream_revision must be a full 40-64 digit hexadecimal commit id")
    if not upstream.is_dir():
        raise ValueError(f"upstream checkout does not exist: {upstream}")
    claims = manifest.get("claims")
    if not isinstance(claims, list) or not claims:
        raise ValueError("manifest.claims must be a nonempty array")
    ids: set[str] = set()
    checks: list[dict[str, Any]] = []
    for claim in claims:
        if not isinstance(claim, dict) or not isinstance(claim.get("id"), str):
            raise ValueError("each claim needs a string id")
        claim_id = claim["id"]
        if claim_id in ids:
            raise ValueError(f"duplicate claim id: {claim_id}")
        ids.add(claim_id)
        source = claim.get("source")
        target = claim.get("target")
        if not isinstance(source, dict) or not isinstance(target, dict):
            raise ValueError(f"{claim_id}: source and target objects are required")
        if not isinstance(source.get("name"), str) or not LEAN_NAME_RE.fullmatch(source["name"]):
            raise ValueError(f"{claim_id}: source.name must be the fully qualified upstream declaration name")
        relpath = _safe_repo_path(source.get("path", ""), f"{claim_id} source.path")
        source_revision = source.get("revision", revision)
        if not isinstance(source_revision, str) or not REVISION_RE.fullmatch(source_revision):
            raise ValueError(f"{claim_id}: source.revision must be a full hexadecimal commit id")
        source_text = _git_source(upstream, source_revision, relpath)
        start, combined = _check_exact_anchor(
            core, source_text, source.get("begin", ""), source.get("statement", ""), source["name"], claim_id
        )
        binders = source.get("probe_binders", "")
        if not isinstance(binders, str):
            raise ValueError(f"{claim_id}: source.probe_binders must be a string")
        begin = source["begin"]
        _, end_name = _read_name(tokenize(core.uncomment(begin)), 1)
        head = core.uncomment(begin)
        colon = head.rfind(":")
        actual_binders = head[tokenize(head)[end_name - 1].end:colon].strip()
        if " ".join(actual_binders.split()) != " ".join(binders.split()):
            raise ValueError(f"{claim_id}: source.probe_binders must exactly reproduce the complete explicit source binder telescope")
        context_locked = validate_context_lock(core, source_text, source, start, claim_id)
        probe_prelude = validate_probe_prelude(source, claim_id)
        locked_deps = _lock_dependencies(root, upstream, source_revision, source, claim_id)
        _check_dependency_closure(root, upstream, source_revision, core, source_text,
                                  source, start, locked_deps, claim_id)
        replay = claim.get("replay")
        if replay is not None:
            if not isinstance(replay, dict) or not isinstance(replay.get("path"), str) or not isinstance(replay.get("text"), str):
                raise ValueError(f"{claim_id}: replay needs path and exact text fields")
            replay_path = _safe_repo_path(replay["path"], f"{claim_id} replay.path")
            replay_source = _git_source(upstream, source_revision, replay_path)
            offset = replay_source.find(replay["text"])
            replay_clean = core.uncomment(replay["text"])
            if offset < 0 or replay_source.count(replay["text"]) != 1 or not re.search(r"\bdef\s+HasMulVCNDimAtMost\b", replay_clean):
                raise ValueError(f"{claim_id}: replay text must uniquely lock the live source definition and its to_additive command")
            replay_context = replay.get("context", "")
            if not isinstance(replay_context, str) or not replay_context or replay_source.count(replay_context) != 1:
                raise ValueError(f"{claim_id}: replay.context must lock exact source context commands")
            replay_import = replay.get("import", "Mathlib.Tactic")
            replay_kind = replay.get("kind")
            replay_target_name = replay.get("target_name")
            if (replay_kind != "to_additive_rfl_v1" or replay_import != "Mathlib.Tactic"
                    or replay_target_name != "VCDimConvex.HasAddVCNDimAtMost"
                    or replay_path != "FormalConjecturesForMathlib/Combinatorics/Additive/VCDim.lean"
                    or replay_context != "open scoped Pointwise\n\nvariable {G : Type*} [CommGroup G] {A B : Set G} {n d d' : ℕ}\n\n"):
                raise ValueError(f"{claim_id}: only the reviewed Mathlib `to_additive_rfl_v1` replay shape is supported")
            if not replay["text"].startswith("variable (A d n) in\n") or "@[to_additive\n" not in replay["text"]:
                raise ValueError(f"{claim_id}: replay must retain the exact VCₙ `@[to_additive]` declaration shape")
            support = replay.get("support", [])
            if not isinstance(support, list):
                raise ValueError(f"{claim_id}: replay.support must be an array")
            locked_support = []
            for fragment in support:
                if not isinstance(fragment, dict) or not isinstance(fragment.get("path"), str) or not isinstance(fragment.get("text"), str):
                    raise ValueError(f"{claim_id}: every replay support fragment requires path and text")
                support_path = _safe_repo_path(fragment["path"], f"{claim_id} replay support path")
                support_source = _git_source(upstream, source_revision, support_path)
                code = fragment["text"]
                if (support_source.count(code) != 1 or "scoped[EuclideanGeometry] notation \"ℝ³\" => EuclideanSpace ℝ (Fin 3)" not in code
                        or len(code.splitlines()) != 1 or support_path != "FormalConjecturesForMathlib/Geometry/3d.lean"):
                    raise ValueError(f"{claim_id}: unsupported or unlocked replay support fragment")
                locked_support.append({"path": support_path, "text": code})
            generated_namespace = f"AuditReplay{len(checks)}"
            expected_check = (
                f"example {{G : Type*}} [AddCommGroup G] (A : Set G) (n d : ℕ) :\n"
                f"    {generated_namespace}.HasAddVCNDimAtMost A n d = {replay_target_name} A n d := rfl"
            )
            provided_check = replay.get("check")
            if provided_check is not None and provided_check != expected_check:
                raise ValueError(f"{claim_id}: replay.check must exactly match the reviewed generated rfl template")
            claim["_replay"] = {"path": replay_path, "text": replay["text"], "context": replay_context,
                                 "import": replay_import, "kind": replay_kind, "check": expected_check,
                                 "target_name": replay_target_name, "support": locked_support}
        if not isinstance(target.get("file"), str):
            raise ValueError(f"{claim_id}: target.file is required")
        target["file"] = _safe_repo_path(target["file"], f"{claim_id} target.file")
        if not isinstance(target.get("name"), str) or not LEAN_NAME_RE.fullmatch(target["name"]):
            raise ValueError(f"{claim_id}: target.name must be a fully qualified Lean name")
        if not isinstance(target.get("module"), str) or not LEAN_NAME_RE.fullmatch(target["module"]):
            raise ValueError(f"{claim_id}: target.module must be a Lean module name")
        relation = target.get("relation")
        if relation not in {"same", "negation", "lock"}:
            raise ValueError(f"{claim_id}: target.relation must be same, negation, or lock")
        expected_classification = {"same": "solved", "negation": "disproved", "lock": "pending"}[relation]
        classification = target.get("classification", expected_classification)
        if classification != expected_classification:
            raise ValueError(f"{claim_id}: relation={relation} requires classification={expected_classification}")
        checks.append({
            "id": claim_id,
            "source_path": relpath,
            "source_revision": source_revision,
            "source_name": source["name"],
            "source_text": source_text,
            "source_anchor": combined,
            "source_statement": source["statement"],
            "source_binders": binders,
            "source_hash": hashlib.sha256(combined.encode("utf-8")).hexdigest(),
            "dependencies": locked_deps,
            "dependency_targets": sorted({dep["target_name"] for dep in locked_deps.values()}),
            "context_locked": context_locked,
            "target": target,
            "relation": relation,
            "classification": classification,
            "replay": claim.get("_replay"),
            "replay_target_name": claim.get("_replay", {}).get("target_name") if claim.get("_replay") else None,
            "probe_prelude": probe_prelude,
        })
    return manifest, checks, []


def _module_roots(root: Path) -> list[Path]:
    lakefile = root / "lakefile.toml"
    if not lakefile.is_file():
        raise ValueError(f"missing lakefile.toml under {root}")
    config = tomllib.loads(lakefile.read_text(encoding="utf-8"))
    roots: list[Path] = []
    for lib in config.get("lean_lib", []):
        src_dir = lib.get("srcDir", ".")
        roots.append((root / src_dir).resolve())
    if not roots:
        roots.append(root)
    return roots


def _module_for_file(path: Path, root: Path, module_roots: list[Path]) -> str:
    resolved = path.resolve()
    candidates = []
    for src_root in module_roots:
        try:
            rel = resolved.relative_to(src_root)
        except ValueError:
            continue
        if rel.suffix != ".lean":
            continue
        candidates.append((len(src_root.parts), ".".join(rel.with_suffix("").parts)))
    if not candidates:
        raise ValueError(f"Lean file is outside every lake_lib srcDir: {path.relative_to(root)}")
    return max(candidates)[1]


def _make_probe(imports: list[str], checks: list[dict[str, Any]], theorem_names: list[str],
                owned_modules: list[str]) -> str:
    replay_imports = {check["replay"]["import"] for check in checks if check.get("replay")}
    lines = [f"import {name}" for name in sorted(set(imports) | replay_imports)]
    lines.append("")
    support_seen: set[str] = set()
    for check in checks:
        replay = check.get("replay")
        if replay:
            for fragment in replay.get("support", []):
                if fragment["text"] not in support_seen:
                    lines.append(fragment["text"])
                    support_seen.add(fragment["text"])
    if support_seen:
        lines.append("")
    for i, check in enumerate(checks):
        replay = check.get("replay")
        if replay:
            ns = f"AuditReplay{i}"
            check_code = replay["check"].replace("{{namespace}}", ns)
            lines.extend([f"namespace {ns}", replay["context"], replay["text"], "end " + ns, check_code, ""])
    lines.append("-- Proposition identity checks are kernel type checks, not text comparisons.")
    for check in checks:
        statement = f"({check['source_statement']})"
        # Lean warns about an explicitly named forall binder absent from its
        # codomain. An anonymous binder at that position has the same type.
        binders = check["source_binders"]
        def anonymize_unused(match):
            name = match.group(1)
            tail = binders[match.end():] + " " + statement
            return name if re.search(r"(?<!\w)" + re.escape(name) + r"(?!\w)", tail) else "_"
        binders = re.sub(r"(?<=[({⦃])([A-Za-z_]\w*)(?=\s*:)", anonymize_unused, binders)
        target = check["target"]["name"]
        namespace, _, _ = check["source_name"].rpartition(".")
        if namespace:
            lines.append(f"namespace {namespace}")
        lines.extend(check.get("probe_prelude", []))
        for source_dep, dep in sorted(check["dependencies"].items()):
            if dep["target_name"] != source_dep:
                short = source_dep.split(".")[-1]
                lines.append(f'local notation "{short}" => {dep["target_name"]}')
        if check["relation"] == "same":
            if check["source_binders"]:
                lines.append(f"example : ∀ {binders}, {statement} := @{target}")
            else:
                lines.append(f"example : {statement} := {target}")
        elif check["relation"] == "negation":
            if check["source_binders"]:
                lines.append(f"example : ¬ (∀ {binders}, {statement}) := {target}")
            else:
                lines.append(f"example : ¬ {statement} := {target}")
        elif check["source_binders"]:
            lines.append(f"example : {target} = (∀ {binders}, {statement}) := rfl")
        else:
            lines.append(f"example : {target} = {statement} := rfl")
        if namespace:
            lines.append(f"end {namespace}")
    lines.append("")
    # Enumerate theorem constants in exact owned modules. The target list is
    # printed only for constants not already covered as module-owned theorems.
    lines.extend(["open Lean Elab Command", "", "run_cmd do", "  let env ← getEnv"])
    lines.append("  let ownedModules : Array Name := #[" + ", ".join(f"`{m}" for m in owned_modules) + "]")
    lines.append("  let targetNames : Array Name := #[" + ", ".join(f"`{n}" for n in theorem_names) + "]")
    lines.extend([
        "  let mut seenTheoremNames : Std.HashSet Name := {}",
        "  for targetModule in ownedModules do",
        "    let some moduleIdx := env.header.moduleNames.findIdx? (· == targetModule)",
        "      | throwError m!\"audit module not present in environment: {targetModule}\"",
        "    let moduleData := env.header.moduleData[moduleIdx]!",
        "    let mut theoremCount : Nat := 0",
        "    for info in moduleData.constants do",
        "      if let ConstantInfo.thmInfo _ := info then",
        "        theoremCount := theoremCount + 1",
        "        let isPrivate := isPrivateName info.name",
        "        let privateAlias := if isPrivate then Json.str (privateToUserName info.name).toString else Json.null",
        "        let theoremMarker := Json.mkObj [(\"module\", toJson targetModule.toString), (\"module_index\", toJson moduleIdx), (\"kernel_name\", toJson info.name.toString), (\"is_private\", toJson isPrivate), (\"private_alias\", privateAlias)]",
        "        logInfo m!\"AUDIT_OWN_THM_JSON::{theoremMarker.compress}\"",
        "        if !seenTheoremNames.contains info.name then",
        "          seenTheoremNames := seenTheoremNames.insert info.name",
        "          elabCommand (← `(#print axioms $(mkCIdent info.name)))",
        "    logInfo m!\"AUDIT_MODULE::{targetModule}::{moduleIdx}::{theoremCount}\"",
        "  for targetName in targetNames do",
        "    if !seenTheoremNames.contains targetName then",
        "      elabCommand (← `(#print axioms $(mkCIdent targetName)))",
        "",
    ])
    return "\n".join(lines) + "\n"



_AUDIT_MODULE_MARKER = re.compile(r"AUDIT_MODULE::([^\s:]+)::(\d+)::(\d+)")
_AUDIT_THM_MARKER = re.compile(r"AUDIT_OWN_THM_JSON::(\{[^\r\n]*\})")


def _parse_owned_theorem_inventory(
    output: str,
    expected_modules: list[str],
    lexical_public: set[tuple[str, str]] | None = None,
    lexical_private: Counter[tuple[str, str]] | None = None,
) -> tuple[list[str], dict[str, Any], str, list[str]]:
    module_rows: dict[str, tuple[int, int]] = {}
    theorem_rows: list[dict[str, Any]] = []
    axiom_lines: list[str] = []
    problems: list[str] = []
    for line in output.splitlines():
        module_match = _AUDIT_MODULE_MARKER.fullmatch(line)
        theorem_match = _AUDIT_THM_MARKER.fullmatch(line)
        if module_match:
            module, index, count = module_match.group(1), int(module_match.group(2)), int(module_match.group(3))
            if module in module_rows:
                problems.append(f"duplicate module inventory marker: {module}")
            else:
                module_rows[module] = (index, count)
            continue
        if theorem_match:
            try:
                row = json.loads(theorem_match.group(1))
            except json.JSONDecodeError as exc:
                problems.append(f"invalid theorem inventory JSON: {exc}")
                continue
            if (not isinstance(row, dict) or not isinstance(row.get("module"), str)
                    or type(row.get("module_index")) is not int
                    or not isinstance(row.get("kernel_name"), str)
                    or type(row.get("is_private")) is not bool):
                problems.append("theorem inventory record has malformed module/name/classification fields")
                continue
            alias = row.get("private_alias")
            if row["is_private"] and not isinstance(alias, str):
                problems.append(f"private theorem lacks its user-name alias: {row['kernel_name']}")
            if not row["is_private"] and alias is not None:
                problems.append(f"public theorem has an unexpected private alias: {row['kernel_name']}")
            theorem_rows.append(row)
            continue
        axiom_lines.append(line)
    expected = sorted(set(expected_modules))
    if sorted(module_rows) != expected:
        problems.append(f"exact module set mismatch: expected={expected}, found={sorted(module_rows)}")
    indices: dict[int, str] = {}
    for module, (index, count) in module_rows.items():
        if index in indices and indices[index] != module:
            problems.append(f"environment module index {index} reused by {indices[index]} and {module}")
        indices[index] = module
        observed = [row for row in theorem_rows if row["module"] == module]
        if len(observed) != count:
            problems.append(f"thmInfo count mismatch for {module}: marker={count}, names={len(observed)}")
        if any(row["module_index"] != index for row in observed):
            problems.append(f"module index mismatch among theorem markers for {module}")
    if any(row["module"] not in module_rows for row in theorem_rows):
        problems.append("theorem inventory contains a module without an exact module marker")
    names = [row["kernel_name"] for row in theorem_rows]
    occurrence_keys = [(row["module"], row["module_index"], row["kernel_name"]) for row in theorem_rows]
    if len(occurrence_keys) != len(set(occurrence_keys)):
        problems.append("duplicate module-owned theorem occurrence marker")
    unique_names = sorted(set(names))
    if not unique_names:
        problems.append("no module-owned theorem constants were enumerated")
    public_owned = {(row["module"], row["kernel_name"])
                    for row in theorem_rows if not row["is_private"]}
    private_owned = Counter((row["module"], row["private_alias"])
                            for row in theorem_rows if row["is_private"])
    for pair in sorted((lexical_public or set()) - public_owned):
        problems.append(f"lexical public theorem is absent or misattributed in thmInfo inventory: {pair}")
    for pair, needed in (lexical_private or Counter()).items():
        if private_owned[pair] < needed:
            problems.append(
                f"lexical private theorem alias is absent or misattributed in thmInfo inventory: {pair}"
            )
    occurrence_records = [{"module": row["module"], "module_index": row["module_index"],
                           "kernel_name": row["kernel_name"], "is_private": row["is_private"],
                           "private_alias": row["private_alias"]}
                          for row in theorem_rows]
    occurrence_records.sort(key=lambda row: (row["module"], row["module_index"], row["kernel_name"]))
    inventory = {
        "modules": [{"module": module, "module_index": module_rows[module][0],
                     "theorem_count": module_rows[module][1]}
                    for module in expected if module in module_rows],
        "occurrence_count": len(theorem_rows),
        "theorem_count": len(unique_names),
        "kernel_names": unique_names,
        "occurrences": occurrence_records,
    }
    inventory_payload = json.dumps(inventory, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
    inventory["sha256"] = hashlib.sha256(inventory_payload.encode("utf-8")).hexdigest()
    return unique_names, inventory, "\n".join(axiom_lines) + "\n", problems

def audit_inputs_digest(root: Path, manifest_path: Path, audit_files: tuple[str, ...] | list[str] = (),
                        generated_probe: str | None = None,
                        generated_probe_sha256: str | None = None) -> str:
    """Hash only files that determine the Lean audit result; stable across reports and receipts."""
    entries: dict[str, bytes] = {}
    for directory, dirs, files in os.walk(root):
        dirs[:] = sorted(d for d in dirs if d not in {".git", ".lake", "__pycache__", "state", "reports"})
        for filename in files:
            path = Path(directory) / filename
            if path.suffix == ".lean":
                entries[path.relative_to(root).as_posix()] = path.read_bytes()
    for rel in ("lakefile.toml", "lean-toolchain", "lake-manifest.json", "engine/audit.py", "scripts/audit.py", *audit_files):
        path = root / _safe_repo_path(rel, "audit input path")
        if path.is_file():
            entries[rel] = path.read_bytes()
    try:
        manifest_rel = manifest_path.relative_to(root).as_posix()
    except ValueError as exc:
        raise ValueError("manifest must be inside root for audit input digest") from exc
    entries[manifest_rel] = manifest_path.read_bytes()
    if generated_probe is not None and generated_probe_sha256 is not None:
        raise ValueError("pass generated_probe or generated_probe_sha256, not both")
    hashes = {rel: hashlib.sha256(content.replace(b"\r\n", b"\n")).digest()
              for rel, content in entries.items()}
    if generated_probe is not None:
        hashes["@generated/Audit.lean"] = hashlib.sha256(generated_probe.encode("utf-8")).digest()
    elif generated_probe_sha256 is not None:
        hex_digest = generated_probe_sha256.removeprefix("sha256:")
        if not re.fullmatch(r"[0-9a-f]{64}", hex_digest):
            raise ValueError("generated_probe_sha256 must be a lowercase SHA-256 hex digest")
        hashes["@generated/Audit.lean"] = bytes.fromhex(hex_digest)
    digest = hashlib.sha256()
    for rel, file_digest in sorted(hashes.items()):
        digest.update(rel.encode("utf-8"))
        digest.update(b"\0")
        digest.update(file_digest)
    return "sha256:" + digest.hexdigest()


_tree_digest = audit_inputs_digest


def _manifest_digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def _write_receipt(path: Path, root: Path, manifest_path: Path, manifest: dict[str, Any],
                   check: dict[str, Any], all_names: list[str], inventory: dict[str, Any], tree: str,
                   probe_text: str) -> None:
    try:
        manifest_rel = manifest_path.relative_to(root).as_posix()
    except ValueError as exc:
        raise ValueError("receipt requires the manifest to be inside the audited root") from exc
    target = check["target"]
    replays = []
    for i, item in enumerate(check for check in manifest.get("_checks", [])):
        replay = item.get("replay")
        if not replay:
            continue
        namespace = f"AuditReplay{i}"
        generated_check = replay["check"].replace("{{namespace}}", namespace)
        replay_module = "\n".join([f"namespace {namespace}", replay["context"], replay["text"],
                                     f"end {namespace}", generated_check, ""])
        replay_entry = {
            "status": "passed",
            "tag": "to_additive_rfl_v1",
            "source_path": replay["path"],
            "import": replay["import"],
            "source_sha256": hashlib.sha256(replay["text"].encode("utf-8")).hexdigest(),
            "context_sha256": hashlib.sha256(replay["context"].encode("utf-8")).hexdigest(),
            "check_sha256": hashlib.sha256(generated_check.encode("utf-8")).hexdigest(),
            "generated_module_sha256": hashlib.sha256(replay_module.encode("utf-8")).hexdigest(),
            "generated_probe_sha256": hashlib.sha256(probe_text.encode("utf-8")).hexdigest(),
            "source_name": "HasMulVCNDimAtMost",
            "generated_name": f"{namespace}.HasAddVCNDimAtMost",
            "target_name": item.get("replay_target_name", "VCDimConvex.HasAddVCNDimAtMost"),
            "target_module": item.get("target", {}).get("module"),
            "support": [
                {"source_path": fragment["path"],
                 "source_sha256": hashlib.sha256(fragment["text"].encode("utf-8")).hexdigest()}
                for fragment in replay.get("support", [])
            ],
        }
        canonical = json.dumps({k: v for k, v in replay_entry.items() if k != "status"}, sort_keys=True, separators=(",", ":"))
        replay_entry["replay_hash"] = hashlib.sha256(canonical.encode("utf-8")).hexdigest()
        replays.append(replay_entry)
    receipt = {
        "receipt_version": 2,
        "status": "audit_passed",
        "claim_id": check["id"],
        "classification": check["classification"],
        "upstream_revision": manifest["upstream_revision"],
        "source_revision": check["source_revision"],
        "source_name": check["source_name"],
        "source_path": check["source_path"],
        "source_anchor_sha256": check["source_hash"],
        "source_dependency_sha256": {
            name: {"upstream": dep["sha256"], "local": dep.get("local_sha256"),
                   "path": dep["path"], "target_file": dep.get("target_file"),
                   "target_name": dep["target_name"],
                   "verification": "exact_copy" if dep.get("target_file") else "source_only"}
            for name, dep in sorted(check["dependencies"].items())
        },
        "target_file": target["file"],
        "target_name": target["name"],
        "target_module": target["module"],
        "relation": check["relation"],
        "manifest_path": manifest_rel,
        "manifest_sha256": _manifest_digest(manifest_path),
        "audited_tree": tree,
        "audit_inputs_sha256": tree,
        "generated_probe_sha256": hashlib.sha256(probe_text.encode("utf-8")).hexdigest(),
        "kernel_replays": replays,
        "lake_build_exit": 0,
        "declaration_inventory": inventory,
        "axiom_audit": {
            "status": "passed",
            "report_count": len(all_names),
            "reported_names": all_names,
        },
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(receipt, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1], help="Lean project root")
    parser.add_argument("--upstream", type=Path, required=True, help="checkout containing the pinned source commit")
    parser.add_argument("--manifest", type=Path, required=True, help="JSON claim and source-lock manifest")
    parser.add_argument("--receipt", type=Path, help="write a fresh JSON receipt after every audit stage passes")
    parser.add_argument("--claim-id", help="claim to include in --receipt (required for a multi-claim manifest)")
    parser.add_argument("--emit", action="append", nargs=2, metavar=("CLAIM_ID", "RECEIPT"),
                        default=[], help="issue another claim's receipt from the same verified build and probe")
    args = parser.parse_args(argv)
    root = args.root.resolve()
    upstream = args.upstream.resolve()
    manifest_path = args.manifest.resolve()

    try:
        core = _load_core(root)
        manifest, checks, _ = _validate_manifest(root, manifest_path, upstream, core)
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 1

    attempts = root / "attempts"
    if not attempts.is_dir():
        print(f"ERROR: missing attempts directory: {attempts}", file=sys.stderr)
        return 1
    declarations, problems = scan_declarations(core, core.lean_files(attempts), root)
    lean = core.lean_files(root)
    problems.extend(core.scan_placeholders(lean, root))

    public_declarations = [item for item in declarations if not item["private"]]
    decl_by_name = {item["name"]: item for item in public_declarations}
    target_names: list[str] = []
    manifest_imports = manifest.get("imports", [])
    if not isinstance(manifest_imports, list):
        problems.append("manifest.imports must be an array of Lean module names")
        manifest_imports = []
    imports = set()
    owned_modules: set[str] = set()
    lexical_public: set[tuple[str, str]] = set()
    lexical_private: Counter[tuple[str, str]] = Counter()
    try:
        module_roots = _module_roots(root)
        for attempt_file in core.lean_files(attempts):
            attempt_module = _module_for_file(attempt_file, root, module_roots)
            owned_modules.add(attempt_module)
            imports.add(attempt_module)
        for check in checks:
            target = check["target"]
            target_file = root / target["file"]
            if not target_file.is_file():
                problems.append(f"claim {check['id']}: missing target file {target['file']}")
                continue
            computed_module = _module_for_file(target_file, root, module_roots)
            if target["module"] != computed_module:
                problems.append(
                    f"claim {check['id']}: target.module {target['module']} does not match file module {computed_module}"
                )
            imports.add(computed_module)
            owned_modules.add(computed_module)
            target_names.append(target["name"])
            target_names.extend(check["dependency_targets"])
            if check["relation"] in {"same", "negation"} and target["name"] not in decl_by_name:
                problems.append(f"claim {check['id']}: target is not an inventoried theorem/lemma")
            if check["relation"] == "lock" and target["name"] in decl_by_name:
                problems.append(f"claim {check['id']}: relation=lock expects a proposition definition, not theorem/lemma")
        for item in declarations:
            item_module = _module_for_file(item["file"], root, module_roots)
            imports.add(item_module)
            if item["private"]:
                lexical_private[(item_module, item["name"])] += 1
            else:
                lexical_public.add((item_module, item["name"]))
    except (ValueError, OSError) as exc:
        problems.append(str(exc))
    for value in manifest_imports:
        if not isinstance(value, str) or not LEAN_NAME_RE.fullmatch(value):
            problems.append(f"invalid manifest import module: {value!r}")
        else:
            imports.add(value)
    # The elaborated module inventory supersedes lexical declaration discovery for
    # theorem coverage. Keep target_names separately because locked targets can be defs.
    all_names: list[str] = []
    if args.receipt:
        if args.claim_id is None and len(checks) != 1:
            problems.append("--claim-id is required with --receipt for a multi-claim manifest")
        elif args.claim_id is not None and args.claim_id not in {check["id"] for check in checks}:
            problems.append(f"unknown --claim-id: {args.claim_id}")
    elif args.claim_id is not None:
        problems.append("--claim-id requires --receipt")
    requests = [(name, Path(destination).resolve()) for name, destination in args.emit]
    if args.receipt and checks:
        requests.append((args.claim_id or checks[0]["id"], args.receipt.resolve()))
    if len({p for _, p in requests}) != len(requests):
        problems.append("each receipt needs its own destination")
    if any(name not in {c["id"] for c in checks} for name, _ in requests):
        problems.append("unknown claim in receipt request")
    if problems:
        print("ERROR: source/manifest audit failed", file=sys.stderr)
        print("\n".join(f"- {problem}" for problem in problems), file=sys.stderr)
        return 1

    manifest_hash_before = _manifest_digest(manifest_path)
    audit_files = manifest.get("audit_files", [])
    if not isinstance(audit_files, list) or any(not isinstance(p, str) for p in audit_files):
        print("ERROR: manifest.audit_files must be an array of repository-relative paths", file=sys.stderr)
        return 1
    probe_text = _make_probe(sorted(imports), checks, sorted(set(target_names)), sorted(owned_modules))
    manifest["_checks"] = checks
    tree_before = audit_inputs_digest(root, manifest_path, audit_files, probe_text)

    build = subprocess.run(["lake", "build"], cwd=root, text=True, encoding="utf-8", errors="replace",
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if build.returncode:
        print(build.stdout, file=sys.stderr)
        print("ERROR: lake build failed", file=sys.stderr)
        return build.returncode

    with tempfile.TemporaryDirectory(prefix="math-gacha-multi-audit-") as temp:
        probe = Path(temp) / "Audit.lean"
        probe.write_text(probe_text, encoding="utf-8")
        result = subprocess.run(["lake", "env", "lean", str(probe)], cwd=root, text=True,
                                encoding="utf-8", errors="replace", stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        print("ERROR: proposition identity or Lean axiom probe failed", file=sys.stderr)
        return result.returncode
    inventory_names, inventory, axiom_output, inventory_problems = _parse_owned_theorem_inventory(
        result.stdout, sorted(owned_modules), lexical_public, lexical_private)
    all_names = sorted(set(inventory_names) | set(target_names))
    problems = inventory_problems + core.parse_axiom_output(axiom_output, all_names)
    if problems:
        print("ERROR: axiom audit failed", file=sys.stderr)
        print("\n".join(f"- {problem}" for problem in problems), file=sys.stderr)
        return 1

    tree_after = audit_inputs_digest(root, manifest_path, audit_files, probe_text)
    if tree_after != tree_before or _manifest_digest(manifest_path) != manifest_hash_before:
        print("ERROR: audited source tree or manifest changed during the audit", file=sys.stderr)
        return 1

    print("Raw #print axioms output:")
    print(axiom_output, end="" if axiom_output.endswith("\n") else "\n")
    for check in checks:
        print(f"Source lock: {check['source_revision']}:{check['source_path']} "
              f"sha256={check['source_hash']} -> {check['target']['name']} ({check['relation']})")
    print(f"Audit passed: lake build; {len(checks)} source claims; {len(all_names)} axiom reports; "
          f"{len(lean)} Lean files scanned; {inventory['theorem_count']} module-owned theorem constants inventoried.")
    for claim_id, destination in requests:
        check = next(check for check in checks if check["id"] == claim_id)
        try:
            _write_receipt(destination, root, manifest_path, manifest, check, all_names, inventory,
                           tree_after, probe_text)
        except (OSError, ValueError) as exc:
            print(f"ERROR: could not write audit receipt: {exc}", file=sys.stderr)
            return 1
        print(f"Fresh audit receipt written: {destination}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
