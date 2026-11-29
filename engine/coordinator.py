#!/usr/bin/env python3
"""Locked, deterministic coordinator for the research attempt portfolio.

PORTFOLIO.json and its referenced history archives hold the authoritative state.
QUEUE.json can be rebuilt from the current portfolio and its pinned scout catalog.
"""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib
import importlib.util
import json
import math
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path, PureWindowsPath
from typing import Any, Callable, Iterator


VERSION = 1
TIERS = {"T1", "T2", "T3", "T4"}
HARD_TIERS = {"T3", "T4"}
ACTIVE_ACTUAL = {"assigned", "working", "blocked"}
DECISIONS = {"open", "pending_audit", "pending_review", "statement_bug", "solved", "disproved", "archived"}


def _load_draw_rules() -> Any:
    rules_path = Path(__file__).with_name("draw_rules.py")
    module_spec = importlib.util.spec_from_file_location("coordinator_draw_rules", rules_path)
    if module_spec is None or module_spec.loader is None:
        raise RuntimeError(f"Cannot load draw rules: {rules_path}")
    module = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(module)
    return module


DRAW_RULES = _load_draw_rules()


def _load_state_shard_adapter() -> Any:
    adapter_path = Path(__file__).with_name("state_shards.py")
    module_spec = importlib.util.spec_from_file_location("coordinator_state_shards", adapter_path)
    if module_spec is None or module_spec.loader is None:
        raise RuntimeError(f"Cannot load state shard adapter: {adapter_path}")
    module = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(module)
    return module


STATE_SHARDS = _load_state_shard_adapter()


class CoordinatorError(Exception):
    """A user-correctable coordinator error."""


def _json_bytes(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")


def atomic_json(path: Path, value: Any) -> None:
    """Atomically replace a JSON file using a temp file on the same volume."""
    path = path.resolve()
    path.parent.mkdir(parents=True, exist_ok=True)
    data = _json_bytes(value)
    fd, temp_name = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp_name, path)
        if os.name != "nt":
            dir_fd = os.open(path.parent, os.O_RDONLY)
            try:
                os.fsync(dir_fd)
            finally:
                os.close(dir_fd)
    except BaseException:
        with contextlib.suppress(OSError):
            os.unlink(temp_name)
        raise


@contextlib.contextmanager
def state_lock(state_path: Path) -> Iterator[None]:
    """Cross-process exclusive lock adjacent to a state file."""
    lock_path = state_path.with_name(state_path.name + ".lock")
    lock_path.parent.mkdir(parents=True, exist_ok=True)
    with open(lock_path, "a+b") as lock_file:
        lock_file.seek(0, os.SEEK_END)
        if lock_file.tell() == 0:
            lock_file.write(b"\0")
            lock_file.flush()
        lock_file.seek(0)
        if os.name == "nt":
            import msvcrt

            while True:
                try:
                    msvcrt.locking(lock_file.fileno(), msvcrt.LK_LOCK, 1)
                    break
                except OSError:
                    time.sleep(0.05)
            try:
                yield
            finally:
                lock_file.seek(0)
                msvcrt.locking(lock_file.fileno(), msvcrt.LK_UNLCK, 1)
        else:
            import fcntl

            fcntl.flock(lock_file.fileno(), fcntl.LOCK_EX)
            try:
                yield
            finally:
                fcntl.flock(lock_file.fileno(), fcntl.LOCK_UN)


def load_state(path: Path) -> dict[str, Any]:
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise CoordinatorError(f"Portfolio not found: {path}; run init first") from exc
    except json.JSONDecodeError as exc:
        raise CoordinatorError(f"Invalid portfolio JSON at {path}: {exc}") from exc
    data = STATE_SHARDS.hydrate_portfolio(data, path)
    validate_state(data)
    return data


def validate_state(data: Any) -> None:
    if not isinstance(data, dict):
        raise CoordinatorError("Portfolio root must be a JSON object")
    required = {"version", "upstream_revision", "round", "seed", "parallelism", "attempts"}
    missing = required - data.keys()
    if missing:
        raise CoordinatorError(f"Portfolio missing required keys: {', '.join(sorted(missing))}")
    if data["version"] != VERSION:
        raise CoordinatorError(f"Unsupported portfolio version: {data['version']!r}")
    if not isinstance(data["round"], int) or data["round"] < 0:
        raise CoordinatorError("Portfolio round must be a nonnegative integer")
    if not isinstance(data["parallelism"], int) or data["parallelism"] < 0:
        raise CoordinatorError("parallelism must be a nonnegative integer")
    if not isinstance(data["attempts"], dict):
        raise CoordinatorError("attempts must be an object keyed by attempt id")
    for key, record in data["attempts"].items():
        if not isinstance(record, dict) or record.get("id") != key:
            raise CoordinatorError(f"Attempt {key!r} must be an object with matching id")
        if record.get("tier") not in TIERS:
            raise CoordinatorError(f"Attempt {key!r} has unsupported tier {record.get('tier')!r}")
        if record.get("status") not in DECISIONS:
            raise CoordinatorError(f"Attempt {key!r} has invalid decision status")
        if not isinstance(record.get("routes", []), list) or not isinstance(record.get("rounds", []), list):
            raise CoordinatorError(f"Attempt {key!r} routes and rounds must be lists")

    seat = data.get("flagship_seat")
    if seat is not None:
        flag = data["attempts"].get("FibonacciPrimes", {})
        if not isinstance(seat, dict) or not isinstance(seat.get("owner"), str) or not seat["owner"].strip():
            raise CoordinatorError("The reserved flagship seat requires a named owner")
        if _hard_cap(data["parallelism"]) < 1 or not flag:
            raise CoordinatorError("The reserved flagship seat requires a registered card and hard-seat capacity")
        if flag["status"] == "open" and (flag["tier"] != "T4" or flag.get("owner") != seat["owner"]
                                          or flag.get("actual_status") not in ACTIVE_ACTUAL):
            raise CoordinatorError("The open FibonacciPrimes flagship must retain its dedicated T4 worker")


def queue_path_for(state_path: Path, requested: str | None) -> Path:
    return Path(requested) if requested else state_path.with_name("QUEUE.json")


def _hard_cap(parallelism: int) -> int:
    return min(2, parallelism // 3)


def _score(record: dict[str, Any]) -> float:
    value = record.get("score", 0)
    try:
        value = float(value)
        return value if math.isfinite(value) else 0.0
    except (TypeError, ValueError):
        return 0.0


def _seed_key(seed: Any, round_no: int, attempt_id: str) -> str:
    raw = f"{seed!r}\0{round_no}\0{attempt_id}".encode("utf-8")
    return hashlib.sha256(raw).hexdigest()


def _queue_snapshot(state: dict[str, Any]) -> dict[str, Any]:
    attempts = state["attempts"]
    open_records = [a for a in attempts.values() if a["status"] == "open"]
    pending_audit = [a for a in attempts.values() if a["status"] == "pending_audit"]
    active = [a for a in attempts.values() if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL]
    open_records.sort(key=lambda a: (0 if a["tier"] in {"T1", "T2"} else 1, -_score(a), a["id"]))
    pending_audit.sort(key=lambda a: a["id"])
    active.sort(key=lambda a: (a.get("owner") or "", a["id"]))
    represented = set(attempts)
    for record in attempts.values():
        represented.update(str(x) for x in record.get("source_ids", []))
    candidates = [c for c in state.get("scout_snapshot", [])
                  if c.get("id") not in represented
                  and not represented.intersection(str(x) for x in c.get("source_ids", []))]
    candidates.sort(key=lambda a: (0 if a["tier"] in {"T1", "T2"} else 1,
                                   -_score(a), a["id"]))
    return {
        "version": VERSION,
        "derived_from": "PORTFOLIO.json",
        "round": state["round"],
        "upstream_revision": state["upstream_revision"],
        "seed": state["seed"],
        "parallelism_cap": state["parallelism"],
        "hard_cap": _hard_cap(state["parallelism"]),
        "hard_tiers": sorted(HARD_TIERS),
        "active": active,
        "pending_audit": pending_audit,
        "claimed_queue": open_records,
        "candidates": candidates,
    }


def _commit(state_path: Path, queue_path: Path, state: dict[str, Any]) -> None:
    validate_state(state)
    STATE_SHARDS.write_portfolio(state_path, state, atomic_json)
    atomic_json(queue_path, _queue_snapshot(state))


def _begin_round(state: dict[str, Any], event: str) -> int:
    state["round"] += 1
    state.setdefault("events", []).append({"round": state["round"], "event": event})
    return state["round"]


def _append_attempt_event(
    record: dict[str, Any], round_no: int, action: str, *, route: str | None = None,
    owner: str | None = None, details: dict[str, Any] | None = None,
) -> None:
    entry: dict[str, Any] = {
        "event_id": f"{record.get('id', 'attempt')}:{round_no}:{len(record.get('rounds', [])) + 1}",
        "round": round_no,
        "action": action,
        "owner": owner,
        "actual_status": record.get("actual_status", "queued"),
        "decision_status": record.get("status", "open"),
    }
    if route:
        entry["route"] = route
        if route not in record.setdefault("routes", []):
            record["routes"].append(route)
    if details:
        entry["details"] = details
    record.setdefault("rounds", []).append(entry)


def _meaningful(text: str) -> bool:
    cleaned = " ".join(text.strip().split())
    if len(cleaned) < 24:
        return False
    rejected = {"todo", "tbd", "n/a", "none", "unknown", "research this", "待定", "暂无", "无"}
    return cleaned.casefold() not in rejected


def _match_attempt_id(attempts: dict[str, dict[str, Any]], candidate_id: str,
                      source_ids: list[str]) -> str | None:
    aliases = set([candidate_id, *source_ids])
    for attempt_id, record in attempts.items():
        if attempt_id in aliases or aliases.intersection(str(x) for x in record.get("source_ids", [])):
            return attempt_id
    return None


def _merge_snapshot_aliases(state: dict[str, Any]) -> int:
    """Attach newly available scout IDs to older attempts without rewriting round history."""
    changed = 0
    for record in state["attempts"].values():
        source = record.get("source") if isinstance(record.get("source"), dict) else {}
        name = str(record.get("source_name", record.get("name", "")))
        path = _portable_path(source.get("path", record.get("path", "")))
        if not name or not path:
            continue
        candidate = next((item for item in state.get("scout_snapshot", [])
                          if str(item.get("name", "")) == name
                          and _portable_path(item.get("path", "")) == path), None)
        if candidate is None:
            continue
        aliases = list(dict.fromkeys([*record.get("source_ids", []), candidate["id"],
                                     *[str(x) for x in candidate.get("source_ids", [])]]))
        if aliases != record.get("source_ids", []):
            record["source_ids"] = aliases
            changed += 1
    return changed


def _portable_path(value: Any, fallback: str = "") -> str:
    """Keep source paths repository-relative and avoid persisting machine paths."""
    text = str(value or fallback).strip().replace("\\", "/")
    win = PureWindowsPath(text)
    path = Path(text)
    if win.is_absolute() or path.is_absolute() or (len(text) >= 2 and text[1] == ":"):
        marker = "/FormalConjectures/"
        marker_at = text.casefold().find(marker.casefold())
        if marker_at >= 0:
            return "FormalConjectures/" + text[marker_at + len(marker):][:1000]
        return win.name or path.name
    return text[:1000]


def _declaration_aliases(name: str, path: str, revision: str = "") -> list[str]:
    normalized_path = _portable_path(path).strip("/")
    values = [name]
    if normalized_path:
        values.extend([f"{normalized_path}#{name}", f"{normalized_path}|{name}"])
    if revision and normalized_path and name:
        digest = hashlib.sha256(f"{revision}\0{normalized_path}\0{name}".encode("utf-8")).hexdigest()[:20]
        values.append(digest)
    return list(dict.fromkeys(x for x in values if x))


AUDIT_RECEIPT_FIELDS = (
    "receipt_version", "status", "claim_id", "classification", "upstream_revision",
    "source_name", "source_path", "source_anchor_sha256", "source_dependency_sha256",
    "target_file", "target_name", "target_module", "relation", "manifest_path",
    "manifest_sha256", "audited_tree", "audit_inputs_sha256", "generated_probe_sha256",
    "kernel_replays", "lake_build_exit", "axiom_audit", "declaration_inventory",
)


def _read_receipt(path: Path) -> dict[str, Any]:
    try:
        receipt = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise CoordinatorError(f"Cannot read audit receipt {path}: {exc}") from exc
    return validate_kernel_receipt(receipt)


def validate_kernel_receipt(receipt: Any) -> dict[str, Any]:
    if not isinstance(receipt, dict):
        raise CoordinatorError("Audit receipt must be a JSON object")
    legacy_fields = tuple(key for key in AUDIT_RECEIPT_FIELDS if key != "declaration_inventory")
    version = receipt.get("receipt_version")
    required_fields = legacy_fields if version == 1 else AUDIT_RECEIPT_FIELDS
    missing = [key for key in required_fields if key not in receipt]
    if missing:
        raise CoordinatorError(f"Audit receipt is missing fields: {', '.join(missing)}")
    if receipt["status"] != "audit_passed" or receipt["lake_build_exit"] != 0:
        raise CoordinatorError("Audit receipt does not record a successful full audit")
    if version not in {1, 2}:
        raise CoordinatorError("Unsupported audit receipt version")
    if not isinstance(receipt["axiom_audit"], dict) or receipt["axiom_audit"].get("status") != "passed":
        raise CoordinatorError("Audit receipt has no successful axiom audit")
    if receipt["relation"] not in {"same", "negation"}:
        raise CoordinatorError("A lock-only receipt cannot resolve a mathematical claim")
    expected_classification = {"same": "solved", "negation": "disproved"}[receipt["relation"]]
    if receipt["classification"] != expected_classification:
        raise CoordinatorError("Receipt classification does not match its audited proposition relation")
    for key in ("source_anchor_sha256", "manifest_sha256"):
        if not isinstance(receipt[key], str) or len(receipt[key]) != 64:
            raise CoordinatorError(f"Audit receipt {key} must be a SHA-256 digest")
    deps = receipt["source_dependency_sha256"]
    if not isinstance(deps, dict):
        raise CoordinatorError("Audit receipt source_dependency_sha256 must be a dependency map")
    replays = receipt["kernel_replays"]
    if not isinstance(replays, list):
        raise CoordinatorError("Audit receipt kernel_replays must be a list")
    replay_by_hash: dict[str, dict[str, Any]] = {}
    for replay in replays:
        required = {"status", "tag", "source_path", "source_sha256", "context_sha256", "check_sha256",
                    "generated_module_sha256", "generated_probe_sha256", "source_name", "generated_name",
                    "target_name", "target_module", "replay_hash"}
        if not isinstance(replay, dict) or not required.issubset(replay):
            raise CoordinatorError("Audit receipt contains an incomplete kernel replay record")
        if replay["status"] != "passed" or replay["tag"] != "to_additive_rfl_v1":
            raise CoordinatorError("Audit receipt kernel replay is not a recognized passed to_additive/rfl certificate")
        if replay["generated_probe_sha256"] != receipt["generated_probe_sha256"]:
            raise CoordinatorError("Kernel replay is not bound to the receipt's generated Lean probe")
        replay_payload = {k: v for k, v in replay.items() if k not in {"status", "replay_hash"}}
        replay_canonical = json.dumps(replay_payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        calculated_replay_hash = hashlib.sha256(replay_canonical.encode("utf-8")).hexdigest()
        if replay["replay_hash"] != calculated_replay_hash:
            raise CoordinatorError("Kernel replay hash does not match its certificate fields")
        for key in ("source_sha256", "context_sha256", "check_sha256", "generated_module_sha256",
                    "generated_probe_sha256"):
            if not isinstance(replay[key], str) or not re.fullmatch(r"[0-9a-fA-F]{64}", replay[key]):
                raise CoordinatorError(f"Kernel replay {key} must be a SHA-256 digest")
        replay_by_hash[replay["replay_hash"]] = replay
    for dep_name, dep in deps.items():
        if not isinstance(dep, dict) or not isinstance(dep.get("upstream"), str) or len(dep["upstream"]) != 64:
            raise CoordinatorError(f"Audit receipt has malformed dependency digest for {dep_name!r}")
        verification = dep.get("verification")
        if verification == "exact_copy":
            if dep.get("local") != dep["upstream"]:
                raise CoordinatorError(f"Exact-copy dependency {dep_name!r} differs between upstream and target")
        elif verification == "source_only":
            if dep.get("local") is not None and dep.get("local") != dep["upstream"]:
                raise CoordinatorError(f"Source-only dependency {dep_name!r} has an unexplained target mismatch")
        elif verification == "kernel_replay":
            local_hash = dep.get("local")
            replay_hash = dep.get("replay_hash")
            replay = replay_by_hash.get(replay_hash)
            if not isinstance(local_hash, str) or not re.fullmatch(r"[0-9a-fA-F]{64}", local_hash) or local_hash == dep["upstream"]:
                raise CoordinatorError(f"Generated dependency {dep_name!r} needs distinct upstream/target hashes")
            if replay is None:
                raise CoordinatorError(f"Generated dependency {dep_name!r} has no matching passed kernel replay")
            if (dep_name.split(".")[-1] != replay["source_name"].split(".")[-1]
                    or dep.get("target_name") != replay["target_name"]):
                raise CoordinatorError(f"Kernel replay does not certify generated dependency {dep_name!r}")
        else:
            raise CoordinatorError(f"Dependency {dep_name!r} has an unknown verification tag")
    if not isinstance(receipt["audited_tree"], str) or not re.fullmatch(r"sha256:[0-9a-fA-F]{64}", receipt["audited_tree"]):
        raise CoordinatorError("Audit receipt audited_tree must be a sha256 digest")
    if receipt["audit_inputs_sha256"] != receipt["audited_tree"]:
        raise CoordinatorError("Audit receipt audited_tree differs from audit_inputs_sha256")
    for key in ("generated_probe_sha256",):
        if not isinstance(receipt[key], str) or not re.fullmatch(r"[0-9a-fA-F]{64}", receipt[key]):
            raise CoordinatorError(f"Audit receipt {key} must be a SHA-256 digest")
    if not isinstance(receipt["axiom_audit"].get("reported_names"), list):
        raise CoordinatorError("Audit receipt axiom audit must list the reported declarations")
    if not isinstance(receipt["axiom_audit"].get("report_count"), int):
        raise CoordinatorError("Audit receipt axiom report_count must be an integer")
    reported_names = receipt["axiom_audit"]["reported_names"]
    if (not all(isinstance(name, str) for name in reported_names)
            or len(reported_names) != len(set(reported_names))
            or receipt["axiom_audit"]["report_count"] != len(reported_names)):
        raise CoordinatorError("Audit receipt axiom report list has duplicates or inconsistent count")
    if receipt["target_name"] not in reported_names:
        raise CoordinatorError("Audit receipt target is absent from the reported theorem/lemma set")
    if version == 2:
        inventory = receipt["declaration_inventory"]
        if not isinstance(inventory, dict):
            raise CoordinatorError("Audit receipt declaration_inventory must be an object")
        modules = inventory.get("modules")
        names = inventory.get("kernel_names")
        count = inventory.get("theorem_count")
        occurrences = inventory.get("occurrences")
        occurrence_count = inventory.get("occurrence_count")
        if (not isinstance(modules, list) or not isinstance(names, list)
                or not isinstance(occurrences, list)
                or type(count) is not int or type(occurrence_count) is not int
                or not all(isinstance(name, str) for name in names)
                or count != len(names) or occurrence_count != len(occurrences)):
            raise CoordinatorError("Audit receipt theorem inventory has malformed names or counts")
        name_set = set(names)
        if names != sorted(name_set):
            raise CoordinatorError("Audit receipt kernel_names must be sorted and unique")
        if any(not isinstance(row, dict) for row in modules):
            raise CoordinatorError("Audit receipt theorem inventory has malformed module rows")
        if any(not isinstance(row.get("module"), str) or not row["module"]
               or type(row.get("module_index")) is not int
               or type(row.get("theorem_count")) is not int or row["theorem_count"] < 0
               for row in modules):
            raise CoordinatorError("Audit receipt theorem inventory has malformed module fields")
        module_names = [row["module"] for row in modules]
        module_indices = [row["module_index"] for row in modules]
        if len(module_names) != len(set(module_names)) or len(module_indices) != len(set(module_indices)):
            raise CoordinatorError("Audit receipt theorem inventory repeats a module or module index")
        module_index_by_name = {row["module"]: row["module_index"] for row in modules}
        occurrence_keys: set[tuple[str, int, str]] = set()
        occurrence_counts: dict[str, int] = {}
        projected_names: set[str] = set()
        for row in occurrences:
            if not isinstance(row, dict):
                raise CoordinatorError("Audit receipt theorem occurrence is malformed")
            module = row.get("module")
            index = row.get("module_index")
            name = row.get("kernel_name")
            is_private = row.get("is_private")
            alias = row.get("private_alias")
            if (not isinstance(module, str) or type(index) is not int or not isinstance(name, str)
                    or type(is_private) is not bool
                    or module not in module_index_by_name or index != module_index_by_name[module]):
                raise CoordinatorError("Audit receipt theorem occurrence has invalid ownership fields")
            if (is_private and not isinstance(alias, str)) or (not is_private and alias is not None):
                raise CoordinatorError("Audit receipt theorem occurrence has an inconsistent private alias")
            occurrence_key = (module, index, name)
            if occurrence_key in occurrence_keys:
                raise CoordinatorError("Audit receipt theorem inventory repeats an occurrence")
            occurrence_keys.add(occurrence_key)
            projected_names.add(name)
            occurrence_counts[module] = occurrence_counts.get(module, 0) + 1
        reported_name_set = set(reported_names)
        if projected_names != name_set:
            raise CoordinatorError("Audit receipt kernel_names do not equal the occurrence-name projection")
        if sum(row["theorem_count"] for row in modules) != occurrence_count:
            raise CoordinatorError("Audit receipt per-module counts do not sum to occurrence_count")
        if any(occurrence_counts.get(row["module"], 0) != row["theorem_count"] for row in modules):
            raise CoordinatorError("Audit receipt per-module occurrence list differs from its count")
        if not name_set.issubset(reported_name_set):
            raise CoordinatorError("Audit receipt axiom reports omit module-owned theorem constants")
        payload = {key: value for key, value in inventory.items() if key != "sha256"}
        canonical = json.dumps(payload, ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        if inventory.get("sha256") != hashlib.sha256(canonical.encode("utf-8")).hexdigest():
            raise CoordinatorError("Audit receipt theorem inventory hash does not match its contents")
    for key in ("claim_id", "upstream_revision", "source_name", "source_path", "target_file",
                "target_name", "target_module", "manifest_path"):
        if not isinstance(receipt[key], str) or not receipt[key].strip():
            raise CoordinatorError(f"Audit receipt {key} must be a nonempty string")
    return receipt


def _run_live_audit_receipt(root: Path, upstream: Path, manifest: Path,
                            claim_id: str, receipt_path: Path) -> dict[str, Any]:
    audit_script = Path(__file__).with_name("audit.py")
    command = [sys.executable, str(audit_script), "--root", str(root), "--upstream", str(upstream),
               "--manifest", str(manifest), "--receipt", str(receipt_path), "--claim-id", claim_id]
    run = subprocess.run(command, cwd=root, text=True, encoding="utf-8", errors="replace",
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if run.returncode != 0:
        raise CoordinatorError(f"Live audit failed with exit {run.returncode}:\n{run.stdout[-8000:]}")
    return _read_receipt(receipt_path)


def _audit_inputs_digest(root: Path, manifest_path: Path, generated_probe_sha256: str) -> str:
    """Use audit.py's exact Lean/config/manifest input digest, excluding coordinator state."""
    audit_script = Path(__file__).with_name("audit.py")
    module_name = "coordinator_live_audit_digest"
    module = sys.modules.get(module_name)
    if module is None:
        spec = importlib.util.spec_from_file_location(module_name, audit_script)
        if spec is None or spec.loader is None:
            raise CoordinatorError(f"Cannot load audit digest helper from {audit_script}")
        module = importlib.util.module_from_spec(spec)
        sys.modules[module_name] = module
        spec.loader.exec_module(module)
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise CoordinatorError(f"Cannot read audited manifest: {exc}") from exc
    audit_files = manifest.get("audit_files", []) if isinstance(manifest, dict) else []
    if not isinstance(audit_files, list):
        raise CoordinatorError("manifest.audit_files must be a list")
    digest = getattr(module, "audit_inputs_digest", None)
    if not callable(digest):
        raise CoordinatorError("engine/audit.py does not expose audit_inputs_digest")
    return digest(root, manifest_path, audit_files=audit_files,
                  generated_probe_sha256=generated_probe_sha256)


def _project_tree_digest(root: Path, manifest_path: Path | None = None,
                         generated_probe_sha256: str | None = None) -> str:
    """Compatibility alias for tests; callers should provide the audited manifest."""
    if manifest_path is None:
        raise CoordinatorError("audit manifest path is required for an audit input digest")
    if generated_probe_sha256 is None:
        raise CoordinatorError("generated probe SHA-256 is required for an audit input digest")
    return _audit_inputs_digest(root, manifest_path, generated_probe_sha256)


def _load_scanner(spec: str) -> Callable[[str], list[dict[str, Any]]]:
    path = Path(spec)
    is_path = spec.endswith(".py") or path.exists() or (len(spec) >= 3 and spec[1] == ":" and spec[2] in "\\/")
    if ":" in spec and not is_path:
        module_spec, attr = spec.rsplit(":", 1)
    else:
        module_spec, attr = spec, "scan"
    path = Path(module_spec)
    if path.suffix == ".py" or path.exists():
        if not path.is_file():
            raise CoordinatorError(f"Scout module path is not a file: {path}")
        module_name = f"coordinator_scout_{hashlib.sha1(str(path.resolve()).encode()).hexdigest()[:12]}"
        module_spec_obj = importlib.util.spec_from_file_location(module_name, path)
        if module_spec_obj is None or module_spec_obj.loader is None:
            raise CoordinatorError(f"Cannot load scout module: {path}")
        module = importlib.util.module_from_spec(module_spec_obj)
        module_spec_obj.loader.exec_module(module)
    else:
        module = importlib.import_module(module_spec)
    scan = getattr(module, attr, None)
    if not callable(scan):
        raise CoordinatorError(f"Scout callable {module_spec}:{attr} is not available")
    return scan


def _validate_scan(raw: Any, scan_path: str) -> list[dict[str, Any]]:
    if not isinstance(raw, list):
        raise CoordinatorError("scout.scan(path) must return a list of dictionaries")
    result: list[dict[str, Any]] = []
    seen: set[str] = set()
    for pos, item in enumerate(raw):
        if not isinstance(item, dict):
            raise CoordinatorError(f"Scout result {pos} is not an object")
        if item.get("id") is None:
            raise CoordinatorError(f"Scout result {pos} has no id")
        attempt_id = str(item["id"]).strip()
        if not attempt_id or attempt_id in seen:
            raise CoordinatorError(f"Scout result has empty or duplicate id {attempt_id!r}")
        seen.add(attempt_id)
        tier = str(item.get("tier", "T1")).upper()
        if tier not in TIERS:
            raise CoordinatorError(f"Scout result {attempt_id!r} must have tier T1, T2, T3, or T4")
        normalized = dict(item)
        normalized["id"] = attempt_id
        normalized["tier"] = tier
        normalized.setdefault("source", {"scan_path": scan_path})
        normalized.setdefault("rationale", "")
        normalized.setdefault("routes", [])
        normalized.setdefault("next_action", "Review scout finding and choose a concrete next action")
        result.append(normalized)
    return result


def _compact_scan_snapshot(scan_path: str, findings: list[dict[str, Any]], round_no: int) -> list[dict[str, Any]]:
    """Keep queue metadata compact; candidates are not portfolio attempts."""
    snapshot: list[dict[str, Any]] = []
    for finding in findings:
        source_ids = list(dict.fromkeys([finding["id"], *[str(x) for x in finding.get("source_ids", [])]]))
        source = finding.get("source")
        if isinstance(source, dict):
            source = {k: str(v)[:1000] for k, v in source.items()
                      if k in {"path", "url", "declaration_id", "kind"}}
        elif source is not None:
            source = str(source)[:1000]
        compact = {
            "id": finding["id"],
            "source_ids": source_ids,
            "name": str(finding.get("name", finding["id"]))[:500],
            "path": _portable_path(finding.get("path"), Path(scan_path).name),
            "tier": finding["tier"],
            "score": _score(finding),
            "source": source or {"scan_root": Path(scan_path).name},
            "revision": str(finding.get("revision", ""))[:128],
            "base_revision": str(finding.get("base_revision", ""))[:128],
            "rationale": str(finding.get("rationale", ""))[:1200],
            "mainline": str(finding.get("mainline", ""))[:200],
            "next_action": str(finding.get("next_action", "Review finding and choose exact next action"))[:500],
            "snapshot_round": round_no,
        }
        compact["topic_preference"] = DRAW_RULES.annotate_preference(finding)
        snapshot.append(compact)
    return snapshot


def _rebalance_and_assign(state: dict[str, Any], workers: list[str] | None, round_no: int) -> dict[str, Any]:
    """Reconcile explicit, real worker availability and allocate queued work."""
    attempts = state["attempts"]
    parallelism = state["parallelism"]
    hard_cap = _hard_cap(parallelism)
    known_workers = state.get("workers", [])
    explicit_workers = workers is not None
    if explicit_workers:
        workers = list(dict.fromkeys(str(w).strip() for w in workers if str(w).strip()))
        if len(workers) > parallelism:
            raise CoordinatorError(f"{len(workers)} workers exceeds parallelism={parallelism}")
        # This is a pool of available agents for new assignments. Omission from
        # this transient list never releases or pauses a currently owned attempt.
        state["workers"] = list(dict.fromkeys([*state.get("workers", []), *workers]))
        known_workers = workers

    active_hard = [a for a in attempts.values()
                 if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL
                 and a.get("status") == "open" and a.get("tier") in HARD_TIERS]
    active_hard.sort(key=lambda a: (
        0 if state.get("flagship_seat") and a["id"] == "FibonacciPrimes" else 1,
        -_score(a), _seed_key(state["seed"], round_no, a["id"]), a["id"]))
    for record in active_hard[hard_cap:]:
        old_owner = record["owner"]
        record["owner"] = None
        record["actual_status"] = "queued"
        _append_attempt_event(record, round_no, "Released by T3/T4 hard-cap rebalance", owner=old_owner)

    if not explicit_workers:
        return {"assigned": [], "hard_cap": hard_cap, "workers_used": []}

    busy = {a["owner"] for a in attempts.values()
            if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL}
    free = [w for w in known_workers if w not in busy]
    active_count = len(busy)
    if active_count >= parallelism:
        free = []
    queued = [a for a in attempts.values()
              if a["status"] == "open" and a.get("actual_status") not in ACTIVE_ACTUAL
              and not a.get("owner") and a["tier"] in TIERS
              and _meaningful(str(a.get("rationale", "")))]
    queued.sort(key=lambda a: (
        0 if a["tier"] in {"T1", "T2"} else 1,
        a["tier"],
        -_score(a),
        _seed_key(state["seed"], round_no, a["id"]),
        a["id"],
    ))
    active_hard_count = sum(1 for a in attempts.values()
                          if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL
                          and a.get("status") == "open" and a.get("tier") in HARD_TIERS)
    assigned: list[str] = []
    for record in queued:
        if not free or active_count + len(assigned) >= parallelism:
            break
        if record["tier"] in HARD_TIERS and active_hard_count >= hard_cap:
            continue
        owner = free.pop(0)
        record["owner"] = owner
        record["actual_status"] = "assigned"
        _append_attempt_event(record, round_no, record.get("next_action") or "Assigned", owner=owner)
        assigned.append(record["id"])
        if record["tier"] in HARD_TIERS:
            active_hard_count += 1
    return {"assigned": assigned, "hard_cap": hard_cap, "workers_used": sorted(busy | {a["owner"] for a in attempts.values() if a["id"] in assigned})}


class Coordinator:
    def __init__(self, state_path: str | Path, queue_path: str | Path | None = None):
        self.state_path = Path(state_path)
        self.queue_path = queue_path_for(self.state_path, str(queue_path) if queue_path else None)

    def init(self, parallelism: int, upstream_revision: str, seed: int | str, force: bool = False) -> dict[str, Any]:
        if parallelism < 0:
            raise CoordinatorError("parallelism must be nonnegative")
        self.state_path.parent.mkdir(parents=True, exist_ok=True)
        with state_lock(self.state_path):
            if self.state_path.exists() and not force:
                raise CoordinatorError(f"Refusing to overwrite existing portfolio: {self.state_path}")
            state = {
                "version": VERSION,
                "upstream_revision": upstream_revision,
                "round": 0,
                "seed": seed,
                "parallelism": parallelism,
                "attempts": {},
                "workers": [],
                "scout_snapshot": [],
                "events": [],
            }
            _begin_round(state, "Portfolio initialized")
            _commit(self.state_path, self.queue_path, state)
            return state

    def sync(self, scan_path: str, scout_module: str = "scout", workers: list[str] | None = None,
             upstream_revision: str | None = None) -> dict[str, Any]:
        scanner = _load_scanner(scout_module)
        findings = _validate_scan(scanner(scan_path), scan_path)
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            expected_revision = state["upstream_revision"]
            if upstream_revision is not None and upstream_revision != expected_revision:
                raise CoordinatorError(
                    f"Requested upstream revision {upstream_revision!r} differs from portfolio pin {expected_revision!r}"
                )
            revisions = {str(item.get("revision", "")) for item in findings}
            if findings and ("" in revisions or revisions != {expected_revision}):
                raise CoordinatorError(
                    f"Scout snapshot revision(s) {sorted(revisions)!r} do not exactly match portfolio pin {expected_revision!r}; "
                    "dirty or differently pinned source snapshots cannot be synchronized"
                )
            round_no = _begin_round(state, "Scout refresh" if workers is None else "Scout refresh and worker rebalance")
            state["scout_snapshot"] = _compact_scan_snapshot(scan_path, findings, round_no)
            _merge_snapshot_aliases(state)
            allocation = _rebalance_and_assign(state, workers, round_no)
            _commit(self.state_path, self.queue_path, state)
            return {"round": round_no, "findings": len(findings), **allocation}

    def register(self, attempt_id: str, tier: str, name: str, source: str, rationale: str,
                 next_action: str, route: str | None = None, mainline: str | None = None) -> dict[str, Any]:
        tier = tier.upper()
        if tier not in TIERS:
            raise CoordinatorError("register tier must be T1, T2, T3, or T4")
        if not _meaningful(rationale):
            raise CoordinatorError("rationale must state a substantive reason (at least 24 characters)")
        if not next_action.strip():
            raise CoordinatorError("next_action must record an exact concrete action")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            normalized_source = _portable_path(source)
            aliases = _declaration_aliases(name, normalized_source, state["upstream_revision"])
            aliases.insert(0, attempt_id)
            matching_scan = next((c for c in state.get("scout_snapshot", [])
                                  if c.get("name") == name
                                  and _portable_path(c.get("path")) == normalized_source), None)
            if matching_scan is not None:
                aliases.extend(matching_scan.get("source_ids", []))
                aliases.append(matching_scan["id"])
            matched_id = _match_attempt_id(state["attempts"], attempt_id, aliases)
            if matched_id is not None:
                raise CoordinatorError(f"Declaration already represented by attempt {matched_id!r}")
            round_no = _begin_round(state, "Manual scout registration")
            record = {
                "id": attempt_id,
                "tier": tier,
                "status": "open",
                "validation_status": "Partial",
                "owner": None,
                "actual_status": "queued",
                "routes": [route] if route else [],
                "rounds": [],
                "next_action": next_action,
                "source": {"path": normalized_source, "kind": "manual-scout"},
                "source_ids": list(dict.fromkeys(aliases)),
                "rationale": rationale,
                "validation_status": "Partial",
                "name": name,
                "score": 0,
                "discovered_round": round_no,
                "mainline": mainline or "",
            }
            if mainline:
                record["mainline"] = mainline
            _append_attempt_event(record, round_no, "Manually scouted declaration registered", route=route,
                details={"rationale": rationale, "source": normalized_source})
            state["attempts"][attempt_id] = record
            _commit(self.state_path, self.queue_path, state)
            return record

    def claim(self, candidate_id: str, rationale: str, next_action: str,
              owner: str | None = None) -> dict[str, Any]:
        """Promote one queue candidate into the authoritative attempt portfolio."""
        if not _meaningful(rationale):
            raise CoordinatorError("claim requires a substantive rationale (at least 24 characters)")
        if not next_action.strip():
            raise CoordinatorError("claim requires an exact next_action")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            candidate = next((c for c in state.get("scout_snapshot", [])
                              if candidate_id == c["id"] or candidate_id in c.get("source_ids", [])), None)
            if candidate is None:
                raise CoordinatorError(f"No current scout candidate matches {candidate_id!r}; run sync")
            existing = _match_attempt_id(state["attempts"], candidate["id"], candidate.get("source_ids", []))
            if existing is not None:
                raise CoordinatorError(f"Candidate already represented by attempt {existing!r}")
            round_no = _begin_round(state, "Scouted candidate claimed")
            record = {
                "id": candidate["id"],
                "source_ids": candidate.get("source_ids", [candidate["id"]]),
                "tier": candidate["tier"],
                "status": "open",
                "validation_status": "Partial",
                "owner": None,
                "actual_status": "queued",
                "routes": [],
                "rounds": [],
                "next_action": next_action,
                "source": candidate.get("source", {"path": candidate.get("path"), "kind": "scout"}),
                "rationale": rationale,
                "name": candidate.get("name", candidate["id"]),
                    "path": candidate.get("path"),
                "score": candidate.get("score", 0),
                "mainline": candidate.get("mainline", ""),
                "discovered_round": candidate.get("snapshot_round", round_no),
            }
            if owner:
                self._bind_in_state(state, record, owner, "assigned", round_no)
            _append_attempt_event(record, round_no, "Candidate claimed into portfolio", details={
                "rationale": rationale,
                "source": record["source"],
                "owner": owner,
            })
            state["attempts"][record["id"]] = record
            _commit(self.state_path, self.queue_path, state)
            return record

    def draw(self, owner: str, next_action: str = "Inspect the selected declaration and record a concrete proof route") -> dict[str, Any]:
        """Uniformly draw one unclaimed T1/T2 candidate and bind it atomically."""
        if not owner.strip():
            raise CoordinatorError("draw requires a real worker ID")
        if not next_action.strip():
            raise CoordinatorError("draw requires an exact next_action")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            if state["parallelism"] == 0:
                raise CoordinatorError("parallelism is zero; cannot assign a worker")
            current_assignment = next((a for a in state["attempts"].values()
                                      if a.get("owner") == owner and a.get("actual_status") in ACTIVE_ACTUAL
                                      and a.get("status") == "open" and a.get("draw")), None)
            if current_assignment is not None:
                return current_assignment
            owner_assignment = next((a for a in state["attempts"].values()
                                     if a.get("owner") == owner and a.get("actual_status") in ACTIVE_ACTUAL
                                     and a.get("status") == "open"), None)
            if owner_assignment is not None:
                raise CoordinatorError(f"Owner {owner!r} already owns active attempt {owner_assignment['id']!r}")
            active_count = sum(
                1 for a in state["attempts"].values()
                if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL
            )
            if active_count >= state["parallelism"]:
                raise CoordinatorError("All total worker seats are already assigned")
            represented = set(state["attempts"])
            for record in state["attempts"].values():
                represented.update(str(x) for x in record.get("source_ids", []))
            eligible = [c for c in state.get("scout_snapshot", [])
                        if c["tier"] in {"T1", "T2"}
                        and c["id"] not in represented
                        and not represented.intersection(str(x) for x in c.get("source_ids", []))]
            eligible.sort(key=lambda c: c["id"])
            if not eligible:
                raise CoordinatorError("No unclaimed T1/T2 scout candidates remain")
            round_no = _begin_round(state, "Deterministic uniform candidate draw")
            seed_text = f"{state['seed']!r}\0{round_no}"
            draw_receipt = DRAW_RULES.build_draw_receipt(
                eligible,
                seed_text,
                round_no,
                max((int(c.get("snapshot_round", 0)) for c in eligible), default=0),
            )
            selected = next(c for c in eligible if c["id"] == draw_receipt["selected_id"])
            rationale = (
                f"Selected by uniform choice from {len(draw_receipt['candidates'])} displayed candidates. "
                f"{draw_receipt['preference_reason']}"
            )
            aliases = list(dict.fromkeys([selected["id"], *selected.get("source_ids", [])]))
            record = {
                "id": selected["id"],
                "source_ids": aliases,
                "tier": selected["tier"],
                "status": "open",
                "validation_status": "Partial",
                "owner": None,
                "actual_status": "queued",
                "routes": [],
                "rounds": [],
                "next_action": next_action,
                "source": selected.get("source", {"scan_root": "unknown"}),
                "rationale": rationale,
                "name": selected.get("name", selected["id"]),
                "path": selected.get("path", ""),
                "score": selected.get("score", 0),
                "mainline": selected.get("mainline", ""),
                "discovered_round": selected.get("snapshot_round", round_no),
                "draw": draw_receipt,
            }
            self._bind_in_state(state, record, owner, "assigned", round_no)
            _append_attempt_event(record, round_no, "Uniformly drawn and bound from scout snapshot",
                                  owner=owner, details=record["draw"])
            state["attempts"][record["id"]] = record
            _commit(self.state_path, self.queue_path, state)
            return record

    @staticmethod
    def _bind_in_state(state: dict[str, Any], record: dict[str, Any], owner: str,
                       actual_status: str, round_no: int) -> None:
        if not owner.strip():
            raise CoordinatorError("owner must be a real nonempty agent identifier")
        if actual_status not in {"assigned", "working", "blocked"}:
            raise CoordinatorError("bound actual_status must be assigned, working, or blocked")
        for other in state["attempts"].values():
            if other["id"] != record["id"] and other.get("owner") == owner and other.get("actual_status") in ACTIVE_ACTUAL:
                raise CoordinatorError(f"Owner {owner!r} already owns active attempt {other['id']!r}")
        active = [a for a in state["attempts"].values()
                  if a.get("owner") and a.get("actual_status") in ACTIVE_ACTUAL and a["id"] != record["id"]]
        if len(active) >= state["parallelism"]:
            raise CoordinatorError("Binding would exceed the total active-worker cap")
        if record["tier"] in HARD_TIERS:
            hard_count = sum(1 for a in active if a.get("status") == "open" and a.get("tier") in HARD_TIERS)
            if hard_count >= _hard_cap(state["parallelism"]):
                raise CoordinatorError("Binding would exceed the T3/T4 hard-attempt cap")
        record["owner"] = owner
        record["actual_status"] = actual_status
        workers = state.setdefault("workers", [])
        if owner not in workers:
            workers.append(owner)
        _append_attempt_event(record, round_no, f"Bound to actual owner {owner}", owner=owner)

    def bind(self, attempt_id: str, owner: str, actual_status: str = "working") -> dict[str, Any]:
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            record = state["attempts"].get(attempt_id)
            if record is None:
                raise CoordinatorError(f"Unknown attempt: {attempt_id}")
            if record["status"] not in {"open", "pending_audit"}:
                raise CoordinatorError("Only open or pending-audit attempts can be bound")
            round_no = _begin_round(state, "Actual agent owner bound")
            self._bind_in_state(state, record, owner, actual_status, round_no)
            _commit(self.state_path, self.queue_path, state)
            return record

    def import_legacy(self, input_path: str | Path, reason: str) -> dict[str, Any]:
        if not _meaningful(reason):
            raise CoordinatorError("legacy import reason must substantiate why this archive is included")
        input_path = Path(input_path)
        try:
            original = json.loads(input_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError) as exc:
            raise CoordinatorError(f"Cannot read legacy JSON {input_path}: {exc}") from exc
        if isinstance(original, list):
            entries = original
        elif isinstance(original, dict):
            entries = original.get("attempts", original.get("results", original.get("items")))
            if isinstance(entries, dict):
                entries = list(entries.values())
        else:
            entries = None
        if not isinstance(entries, list) or not all(isinstance(x, dict) for x in entries):
            raise CoordinatorError("legacy JSON must contain a list or an attempts/results/items collection")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            round_no = _begin_round(state, "Legacy Fibonacci T4 archive import")
            imported: list[str] = []
            for index, item in enumerate(entries):
                raw_id = item.get("declaration_id", item.get("source_declaration_id",
                          item.get("scout_id", item.get("id", item.get("name", item.get("index"))))))
                if raw_id is None:
                    fingerprint = hashlib.sha256(_json_bytes(item)).hexdigest()[:12]
                    raw_id = f"legacy-{fingerprint}"
                attempt_id = str(raw_id)
                old_id = str(item.get("id", raw_id))
                source_ids = list(dict.fromkeys([attempt_id, old_id,
                              *[str(x) for x in item.get("source_ids", [])]]))
                matched_id = _match_attempt_id(state["attempts"], attempt_id, source_ids)
                if matched_id is not None:
                    existing = state["attempts"][matched_id]
                    existing["source_ids"] = list(dict.fromkeys([*existing.get("source_ids", []), *source_ids]))
                    existing.setdefault("legacy_sources", []).append({
                        "path": str(input_path), "record_index": index, "record": item,
                    })
                    existing.setdefault("validation_status", str(item.get("validation_status", item.get("status", "Partial"))))
                    _append_attempt_event(existing, round_no, "Legacy source aligned with existing declaration",
                                          details={"source_path": str(input_path), "legacy_id": old_id,
                                                   "declaration_id": matched_id})
                    imported.append(matched_id)
                    continue
                owner = str(item.get("owner", "moonshot-parity")) if item.get("active", True) else None
                actual_status = str(item.get("actual_status", "working" if owner else "paused"))
                if actual_status not in {"assigned", "working", "blocked", "paused", "closed", "queued"}:
                    actual_status = "working" if owner else "paused"
                record = {
                    "id": attempt_id,
                    "tier": "T4",
                    "status": "open",
                    "validation_status": str(item.get("validation_status", item.get("status", "Partial"))),
                    "owner": owner,
                    "actual_status": actual_status,
                    "routes": [str(item["route"])] if item.get("route") else [],
                    "rounds": [],
                    "next_action": str(item.get("next_action", "Continue the existing low-duty T4 line")),
                    "source": {"path": str(input_path), "kind": "legacy-json", "record_index": index,
                               "record": item},
                    "source_ids": source_ids,
                    "legacy_id": old_id,
                    "rationale": str(item.get("rationale", item.get("reason", reason))),
                    "name": str(item.get("name", raw_id)),
                    "score": item.get("score", 0),
                    "import_reason": reason,
                    "discovered_round": round_no,
                }
                _append_attempt_event(record, round_no, "Legacy T4 record imported with original ownership",
                                      details={"source_path": str(input_path), "import_reason": reason})
                state["attempts"][attempt_id] = record
                if owner and owner not in state.setdefault("workers", []):
                    state["workers"].append(owner)
                imported.append(attempt_id)
            _commit(self.state_path, self.queue_path, state)
            return {"round": round_no, "imported": imported, "skipped_duplicates": len(entries) - len(imported)}

    def result(self, attempt_id: str, action: str, route: str | None = None,
               actual_status: str | None = None, outcome: str | None = None,
               evidence: str | None = None, next_action: str | None = None, *,
               expected_owner: str | None = None,
               expected_rounds: list[dict[str, Any]] | str | int | None = None) -> dict[str, Any]:
        if not action.strip():
            raise CoordinatorError("--action must record the exact action taken or next action")
        if outcome not in {None, "solved", "disproved"}:
            raise CoordinatorError("outcome must be solved or disproved")
        if outcome and not evidence:
            raise CoordinatorError("solved/disproved claims require --evidence and remain pending_audit")
        if actual_status not in {None, "working", "blocked", "paused", "closed"}:
            raise CoordinatorError("actual status must be working, blocked, paused, or closed")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            record = state["attempts"].get(attempt_id)
            if record is None:
                raise CoordinatorError(f"Unknown attempt: {attempt_id}")
            if expected_owner is not None and record.get("owner") != expected_owner:
                raise CoordinatorError("Attempt owner changed while the worker was computing; result was not recorded")
            if expected_rounds is not None:
                current_rounds = record.get("rounds", [])
                if isinstance(expected_rounds, list):
                    matches_rounds = expected_rounds == current_rounds
                elif isinstance(expected_rounds, int):
                    matches_rounds = bool(current_rounds) and current_rounds[-1].get("round") == expected_rounds
                else:
                    last_event_id = current_rounds[-1].get("event_id") if current_rounds else None
                    legacy_last_id = str(current_rounds[-1].get("round")) if current_rounds else None
                    matches_rounds = expected_rounds in {last_event_id, legacy_last_id}
                if not matches_rounds:
                    raise CoordinatorError("Attempt round history changed while the worker was computing; result was not recorded")
            if record["status"] == "archived":
                raise CoordinatorError("Legacy archived attempts cannot receive active results")
            round_no = _begin_round(state, "Work result recorded")
            old_owner = record.get("owner")
            if outcome:
                record["status"] = "pending_audit"
                record["proposed_outcome"] = outcome
                record["evidence_ref"] = evidence
                record["audit_status"] = "pending"
                record["actual_status"] = "closed"
                record["owner"] = None
            elif actual_status:
                record["actual_status"] = actual_status
                if actual_status in {"paused", "closed"}:
                    record["owner"] = None
            else:
                record["actual_status"] = "working"
            if next_action is not None:
                if not next_action.strip():
                    raise CoordinatorError("next_action must be nonempty when supplied")
                record["next_action"] = next_action
            _append_attempt_event(record, round_no, action, route=route, owner=old_owner,
                                  details={"proposed_outcome": outcome, "evidence_ref": evidence,
                                           "actual_status": record.get("actual_status")})
            _commit(self.state_path, self.queue_path, state)
            return record

    def accept_audit(self, attempt_id: str, receipt_path: str | Path, root: str | Path,
                     upstream: str | Path, manifest: str | Path,
                     claim_id: str | None = None) -> dict[str, Any]:
        """Re-run the full audit, then accept only a matching fresh receipt."""
        receipt_path = Path(receipt_path).resolve()
        root_path, upstream_path, manifest_path = (Path(root).resolve(), Path(upstream).resolve(), Path(manifest).resolve())
        supplied = _read_receipt(receipt_path)
        audited_claim_id = claim_id or str(supplied["claim_id"])
        if supplied["claim_id"] != audited_claim_id:
            raise CoordinatorError("Supplied receipt claim_id does not match --claim-id")

        with state_lock(self.state_path):
            initial = load_state(self.state_path)
            record = initial["attempts"].get(attempt_id)
            if record is None:
                raise CoordinatorError(f"Unknown attempt: {attempt_id}")
            if record["status"] != "pending_audit":
                raise CoordinatorError("Only pending_audit attempts can be accepted")
            # A manifest's claim ID is a key for a replay, not necessarily a queue
            # alias. Bind the replay to the actual pinned name, path and polarity below.
            expected_outcome = record.get("proposed_outcome")
            source_name = str(record.get("source_name", record.get("name", "")))
            source_path = _portable_path(record.get("source", {}).get("path", record.get("path", "")))
            expected_revision = initial["upstream_revision"]
            expected_attempt_snapshot = {
                "owner": record.get("owner"),
                "status": record.get("status"),
                "proposed_outcome": record.get("proposed_outcome"),
                "rounds": list(record.get("rounds", [])),
            }
        relation_for = {"solved": "same", "disproved": "negation"}
        if expected_outcome not in relation_for:
            raise CoordinatorError("Pending attempt has no auditable solved/disproved proposal")
        if supplied["upstream_revision"] != expected_revision:
            raise CoordinatorError("Receipt upstream_revision differs from PORTFOLIO upstream_revision")
        if supplied["source_name"] != source_name:
            raise CoordinatorError(f"Receipt source name mismatch: expected {source_name!r}")
        if _portable_path(supplied["source_path"]) != source_path:
            raise CoordinatorError(f"Receipt source path mismatch: expected {source_path!r}")
        if supplied["relation"] != relation_for[expected_outcome] or supplied["classification"] != expected_outcome:
            raise CoordinatorError("Audited proposition polarity does not match the submitted outcome")
        try:
            manifest_relative = manifest_path.relative_to(root_path).as_posix()
        except ValueError as exc:
            raise CoordinatorError("Audit manifest must be inside the audited root") from exc
        if str(supplied["manifest_path"]).replace("\\", "/") != manifest_relative:
            raise CoordinatorError("Receipt manifest_path differs from the requested manifest")

        with tempfile.TemporaryDirectory(prefix="coordinator-live-audit-") as temp:
            fresh = _run_live_audit_receipt(root_path, upstream_path, manifest_path,
                                            audited_claim_id, Path(temp) / "receipt.json")
        differences = [key for key in AUDIT_RECEIPT_FIELDS if supplied.get(key) != fresh.get(key)]
        if differences:
            raise CoordinatorError("Supplied receipt does not match the live audit for: " + ", ".join(differences))
        if fresh["upstream_revision"] != expected_revision:
            raise CoordinatorError("Live audit upstream_revision differs from PORTFOLIO upstream_revision")
        if fresh["source_name"] != source_name or _portable_path(fresh["source_path"]) != source_path:
            raise CoordinatorError("Live audit source declaration does not match the portfolio attempt")
        if fresh["relation"] != relation_for[expected_outcome] or fresh["classification"] != expected_outcome:
            raise CoordinatorError("Live audit polarity does not match the submitted outcome")
        if str(fresh["manifest_path"]).replace("\\", "/") != manifest_relative:
            raise CoordinatorError("Live audit used a different manifest")

        with state_lock(self.state_path):
            state = load_state(self.state_path)
            current = state["attempts"].get(attempt_id)
            if current is None or current["status"] != "pending_audit":
                raise CoordinatorError("Attempt changed while audit was running")
            current_snapshot = {
                "owner": current.get("owner"),
                "status": current.get("status"),
                "proposed_outcome": current.get("proposed_outcome"),
                "rounds": list(current.get("rounds", [])),
            }
            if state["upstream_revision"] != expected_revision or current_snapshot != expected_attempt_snapshot:
                raise CoordinatorError("Attempt or upstream pin changed while audit was running; rerun acceptance")
            if _audit_inputs_digest(root_path, manifest_path, fresh["generated_probe_sha256"]) != fresh["audited_tree"]:
                raise CoordinatorError("Lean/configuration tree changed after the full audit; rerun acceptance")
            if hashlib.sha256(manifest_path.read_bytes().replace(b"\r\n", b"\n")).hexdigest() != fresh["manifest_sha256"]:
                raise CoordinatorError("Audit manifest changed after the full audit; rerun acceptance")
            round_no = _begin_round(state, "Successful live audit accepted")
            current["status"] = "pending_review"
            current["validation_status"] = "Under-Review"
            current["review_status"] = "pending"
            current["kernel_outcome"] = expected_outcome
            current["audit_status"] = "accepted"
            current["next_action"] = "交由独立审稿人核查题意、非退化性、在先结果与内核复现。"
            current["audit_receipt"] = {key: fresh[key] for key in AUDIT_RECEIPT_FIELDS if key in fresh}
            current["audit_accepted_round"] = round_no
            _append_attempt_event(current, round_no, f"Audit accepted: {expected_outcome}",
                                  details={"claim_id": audited_claim_id,
                                           "audited_tree": fresh["audited_tree"],
                                           "manifest_sha256": fresh["manifest_sha256"],
                                           "source_anchor_sha256": fresh["source_anchor_sha256"],
                                           "target_module": fresh["target_module"],
                                           "target_name": fresh["target_name"],
                                           "relation": fresh["relation"]})
            _commit(self.state_path, self.queue_path, state)
            return current

    def apply_review(self, attempt_id: str, root: str | Path | None = None) -> dict[str, Any]:
        """Apply a completed independent referee result after revalidating all live bindings."""
        root_path = Path(root).resolve() if root is not None else self.state_path.resolve().parents[1]
        with state_lock(self.state_path):
            initial = load_state(self.state_path)
            record = initial["attempts"].get(attempt_id)
            if record is None:
                raise CoordinatorError(f"Unknown attempt: {attempt_id}")
            if record.get("status") not in {"pending_review", "statement_bug", "solved", "disproved"}:
                raise CoordinatorError("Only an audited pending review or previously reviewed claim can be reviewed")
            expected = {"status": record.get("status"), "rounds": list(record.get("rounds", [])),
                        "kernel_outcome": record.get("kernel_outcome"),
                        "audit_receipt": record.get("audit_receipt"),
                        "last_review": record.get("referee_review")}
            upstream_revision = initial["upstream_revision"]
        try:
            gate = importlib.import_module("referee_gate")
            verdict = gate.validate_review(root_path, attempt_id, portfolio_record=record, for_application=True)
        except (ImportError, AttributeError, OSError, ValueError, KeyError, TypeError) as exc:
            raise CoordinatorError(f"Independent referee validation failed: {exc}") from exc
        if verdict.get("decision") not in {"approved", "Statement-Bug", "Blocked", "Under-Review"}:
            raise CoordinatorError("Unknown independent referee decision")
        if expected["last_review"] and expected["last_review"].get("review_sha256") == verdict.get("review_sha256"):
            raise CoordinatorError("This exact referee report was already applied")

        with state_lock(self.state_path):
            state = load_state(self.state_path)
            current = state["attempts"].get(attempt_id)
            if current is None or state["upstream_revision"] != upstream_revision:
                raise CoordinatorError("Portfolio or upstream pin changed while the referee report was validated")
            current_snapshot = {"status": current.get("status"), "rounds": list(current.get("rounds", [])),
                                "kernel_outcome": current.get("kernel_outcome"),
                                "audit_receipt": current.get("audit_receipt"),
                                "last_review": current.get("referee_review")}
            if current_snapshot != expected:
                raise CoordinatorError("Attempt changed while the referee report was validated; retry")
            round_no = _begin_round(state, f"Independent referee decision: {verdict['decision']}")
            # The native v2 receipt supersedes any migrated legacy receipt only
            # after the independent gate binds the same claim, target, polarity,
            # source pin and live material. state_shards preserves the old receipt.
            current["audit_receipt"] = verdict["receipt"]
            current["referee_kernel_receipt"] = {
                "path": f"state/referee-kernel/{attempt_id}.json",
                "receipt_sha256": verdict["receipt_sha256"],
                "material_identity_sha256": verdict["material_identity_sha256"],
            }
            if verdict["decision"] == "approved":
                current["status"] = verdict["outcome"]
                current["validation_status"] = "Solved" if verdict["outcome"] == "solved" else "Disproved"
                current["review_status"] = "accepted"
                current["originality_grade"] = verdict["grade"]
                current["next_action"] = "独立复审和内核收据均通过；保留审稿档案及可复核证据。"
            elif verdict["decision"] == "Statement-Bug":
                current["status"] = "statement_bug"
                current["validation_status"] = "Statement-Bug"
                current["review_status"] = "statement_bug"
                current["originality_grade"] = "Statement-Bug"
                current["next_action"] = "修正题意或形式化差异后，重新提交独立复审。"
            elif verdict["decision"] == "Blocked":
                current["status"] = "pending_review"
                current["validation_status"] = "Blocked"
                current["review_status"] = "blocked"
                current["originality_grade"] = verdict["grade"]
                current["next_action"] = "处理审稿中记录的阻塞项，再提交新的独立复审报告。"
            else:
                current["status"] = "pending_review"
                current["validation_status"] = "Under-Review"
                current["review_status"] = "pending"
                current["originality_grade"] = verdict["grade"]
                current["next_action"] = "补齐待审证据后，提交新的独立复审报告。"
            current["referee_review"] = {"review_sha256": verdict["review_sha256"],
                                         "receipt_sha256": verdict["receipt_sha256"],
                                         "reviewer_id": verdict["reviewer_id"],
                                         "dispatch_id": verdict["dispatch_id"],
                                         "grade": verdict["grade"], "decision": verdict["decision"],
                                         "outcome": verdict["outcome"], "applied_round": round_no}
            _append_attempt_event(current, round_no, f"Independent referee applied: {verdict['decision']}",
                                  details={"review_sha256": verdict["review_sha256"],
                                           "receipt_sha256": verdict["receipt_sha256"],
                                           "reviewer_id": verdict["reviewer_id"],
                                           "dispatch_id": verdict["dispatch_id"],
                                           "grade": verdict["grade"], "outcome": verdict["outcome"]})
            _commit(self.state_path, self.queue_path, state)
            return {key: current.get(key) for key in (
                "id", "status", "validation_status", "review_status", "originality_grade",
                "referee_review", "next_action")}

    def migrate_storage(self) -> dict[str, Any]:
        """Convert a legacy snapshot without recording a research or scheduling event."""
        with state_lock(self.state_path):
            logical = load_state(self.state_path)
            before = self.state_path.stat().st_size
            logical_hash = hashlib.sha256(STATE_SHARDS.canonical_bytes(logical)).hexdigest()
            existing = json.loads(self.state_path.read_text(encoding="utf-8"))
            if "_state_shards" not in existing:
                compact = STATE_SHARDS.shard_portfolio(logical, self.state_path)
                if STATE_SHARDS.hydrate_portfolio(compact, self.state_path) != logical:
                    raise CoordinatorError("The staged archive did not preserve the full portfolio")
                atomic_json(self.state_path, compact)
            if load_state(self.state_path) != logical:
                raise CoordinatorError("The installed portfolio did not pass the round-trip check")
            atomic_json(self.queue_path, _queue_snapshot(logical))
            return {"round": logical["round"], "attempts": len(logical["attempts"]),
                    "events": len(logical["events"]), "scout_entries": len(logical["scout_snapshot"]),
                    "receipts": sum("audit_receipt" in record for record in logical["attempts"].values()),
                    "logical_sha256": logical_hash, "bytes_before": before,
                    "bytes_after": self.state_path.stat().st_size, "exact_roundtrip": True}

    def reserve_flagship(self, owner: str) -> dict[str, Any]:
        """Reserve one existing hard seat for the active FibonacciPrimes worker."""
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            record = state["attempts"].get("FibonacciPrimes")
            if (not record or record.get("status") != "open" or record.get("tier") != "T4"
                    or record.get("actual_status") not in ACTIVE_ACTUAL or record.get("owner") != owner):
                raise CoordinatorError("Bind the real flagship worker before reserving its seat")
            seat = {"id": "FibonacciPrimes", "owner": owner, "rounds": "state/RESEARCH_ROUNDS.json"}
            if state.get("flagship_seat") != seat:
                state["flagship_seat"] = seat
                _begin_round(state, "Dedicated FibonacciPrimes research seat reserved")
                _commit(self.state_path, self.queue_path, state)
            return seat

    def promote(self, attempt_id: str, tier: str, reason: str, workers: list[str] | None = None) -> dict[str, Any]:
        tier = tier.upper()
        if tier not in TIERS:
            raise CoordinatorError("promotion tier must be T1, T2, T3, or T4")
        if not _meaningful(reason):
            raise CoordinatorError("promotion reason must be substantive (at least 24 characters)")
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            record = state["attempts"].get(attempt_id)
            if record is None:
                raise CoordinatorError(f"Unknown attempt: {attempt_id}")
            if record["status"] in {"solved", "disproved", "archived"}:
                raise CoordinatorError("closed attempts cannot be promoted")
            round_no = _begin_round(state, f"Tier promotion to {tier}")
            old_tier = record["tier"]
            record["tier"] = tier
            _append_attempt_event(record, round_no, f"Promoted {old_tier} → {tier}",
                                  details={"reason": reason})
            allocation = _rebalance_and_assign(state, workers, round_no)
            _commit(self.state_path, self.queue_path, state)
            return {"attempt": record, **allocation}

    def show(self) -> dict[str, Any]:
        with state_lock(self.state_path):
            return load_state(self.state_path)

    def rebuild_queue(self) -> dict[str, Any]:
        with state_lock(self.state_path):
            state = load_state(self.state_path)
            _merge_snapshot_aliases(state)
            queue = _queue_snapshot(state)
            _commit(self.state_path, self.queue_path, state)
            return queue


def _add_store_args(parser: argparse.ArgumentParser) -> None:
    parser.add_argument("--state", required=True, help="authoritative PORTFOLIO.json path")
    parser.add_argument("--queue", help="derived QUEUE.json path (default: sibling QUEUE.json)")


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        description="Locked, deterministic portfolio coordinator. QUEUE.json is derived from PORTFOLIO.json.")
    sub = parser.add_subparsers(dest="command", required=True)

    init = sub.add_parser("init", help="create a new portfolio")
    _add_store_args(init)
    init.add_argument("--parallelism", type=int, required=True)
    init.add_argument("--upstream-revision", required=True)
    init.add_argument("--seed", required=True, help="deterministic tie-break seed")
    init.add_argument("--force", action="store_true", help="replace an existing state file")

    sync = sub.add_parser("sync", help="refresh scout snapshot; only assign with real --workers")
    _add_store_args(sync)
    sync.add_argument("--scan-path", required=True)
    sync.add_argument("--scout-module", default="scout", help="module[:callable] or .py path; default scout:scan")
    sync.add_argument("--workers", nargs="*", help="currently available real agent IDs; omit to refresh queue only")
    sync.add_argument("--upstream-revision")

    register = sub.add_parser("register", help="register a manually scouted declaration with rationale")
    _add_store_args(register)
    register.add_argument("--id", required=True)
    register.add_argument("--tier", choices=tuple(sorted(TIERS)), required=True)
    register.add_argument("--name", required=True)
    register.add_argument("--source", required=True, help="exact source path or reference")
    register.add_argument("--rationale", required=True, help="substantive reason for opening this attempt")
    register.add_argument("--next-action", required=True, help="exact next action")
    register.add_argument("--route")
    register.add_argument("--mainline", help="one of the existing mainline identifiers")

    claim = sub.add_parser("claim", help="move one current scout candidate into PORTFOLIO")
    _add_store_args(claim)
    claim.add_argument("id")
    claim.add_argument("--rationale", required=True)
    claim.add_argument("--next-action", required=True)
    claim.add_argument("--owner", help="bind immediately to a real agent")

    bind = sub.add_parser("bind", help="bind a registered or claimed attempt to its real owner")
    _add_store_args(bind)
    bind.add_argument("id")
    bind.add_argument("--owner", required=True)
    bind.add_argument("--actual-status", choices=("assigned", "working", "blocked"), default="working")

    draw = sub.add_parser("draw", help="uniformly draw one unclaimed T1/T2 candidate and assign a real worker")
    _add_store_args(draw)
    draw.add_argument("--worker", required=True, help="real agent ID receiving the selected attempt")
    draw.add_argument("--next-action", default="Inspect the selected declaration and record a concrete proof route")

    legacy = sub.add_parser("import-legacy", help="archive one supplied legacy Fibonacci T4 JSON")
    _add_store_args(legacy)
    legacy.add_argument("--input", required=True, help="single legacy JSON path")
    legacy.add_argument("--reason", required=True, help="why these historical records are included")

    result = sub.add_parser("result", help="record exact action and actual status; claims await audit")
    _add_store_args(result)
    result.add_argument("id")
    result.add_argument("--action", required=True, help="exact work action/result")
    result.add_argument("--route")
    result.add_argument("--actual-status", choices=("working", "blocked", "paused", "closed"))
    result.add_argument("--outcome", choices=("solved", "disproved"),
                         help="records proposed outcome as pending_audit, never as verified")
    result.add_argument("--evidence", help="artifact/reference submitted for later audit")
    result.add_argument("--next-action", help="updated concrete next action; otherwise preserve the current one")

    accept = sub.add_parser("accept-audit", help="rerun the full audit and accept a matching successful receipt")
    _add_store_args(accept)
    accept.add_argument("id", help="portfolio attempt ID")
    accept.add_argument("--receipt", required=True, help="receipt emitted by engine/audit.py")
    accept.add_argument("--root", required=True, help="Lean project root used for the audit")
    accept.add_argument("--upstream", required=True, help="pinned upstream checkout")
    accept.add_argument("--manifest", required=True, help="claim manifest used for the audit")
    accept.add_argument("--claim-id", help="audit claim ID (defaults to the receipt claim_id)")

    review = sub.add_parser("apply-review", help="verify and apply one independently dispatched review")
    _add_store_args(review)
    review.add_argument("id", help="portfolio attempt ID")
    review.add_argument("--root", type=Path, help="project root (default: parent of the state directory)")

    promote = sub.add_parser("promote", help="change tier and rebalance under the T3/T4 hard cap")
    _add_store_args(promote)
    promote.add_argument("id")
    promote.add_argument("--tier", choices=tuple(sorted(TIERS)), required=True)
    promote.add_argument("--reason", required=True)
    promote.add_argument("--workers", nargs="*", help="real available agent IDs for reassignment")

    show = sub.add_parser("show", help="print authoritative portfolio")
    _add_store_args(show)

    reserve = sub.add_parser("reserve-flagship", help="retain the assigned flagship T4 worker across scheduling updates")
    _add_store_args(reserve)
    reserve.add_argument("--owner", required=True)

    migrate = sub.add_parser("migrate-storage", help="archive and verify the current portfolio without advancing a round")
    _add_store_args(migrate)

    history = sub.add_parser("history", help="read recent or archived scheduling events")
    _add_store_args(history)
    history.add_argument("--attempt", help="limit history to one attempt ID")
    history.add_argument("--after", type=int, default=-1, help="first excluded event number")
    history.add_argument("--limit", type=int, default=10, help="maximum number of latest matching events")

    rebuild = sub.add_parser("rebuild-queue", help="recreate QUEUE.json from current portfolio")
    _add_store_args(rebuild)
    return parser


def _run(args: argparse.Namespace) -> Any:
    coord = Coordinator(args.state, args.queue)
    if args.command == "init":
        seed: Any = args.seed
        if args.seed.lstrip("+-").isdigit():
            seed = int(args.seed)
        return coord.init(args.parallelism, args.upstream_revision, seed, args.force)
    if args.command == "sync":
        return coord.sync(args.scan_path, args.scout_module, args.workers, args.upstream_revision)
    if args.command == "register":
        return coord.register(args.id, args.tier, args.name, args.source, args.rationale,
                              args.next_action, args.route, args.mainline)
    if args.command == "claim":
        return coord.claim(args.id, args.rationale, args.next_action, args.owner)
    if args.command == "bind":
        return coord.bind(args.id, args.owner, args.actual_status)
    if args.command == "draw":
        return coord.draw(args.worker, args.next_action)
    if args.command == "import-legacy":
        return coord.import_legacy(args.input, args.reason)
    if args.command == "result":
        return coord.result(args.id, args.action, args.route, args.actual_status, args.outcome,
                            args.evidence, args.next_action)
    if args.command == "accept-audit":
        return coord.accept_audit(args.id, args.receipt, args.root, args.upstream, args.manifest, args.claim_id)
    if args.command == "apply-review":
        return coord.apply_review(args.id, args.root)
    if args.command == "promote":
        return coord.promote(args.id, args.tier, args.reason, args.workers)
    if args.command == "show":
        return coord.show()
    if args.command == "reserve-flagship":
        return coord.reserve_flagship(args.owner)
    if args.command == "migrate-storage":
        return coord.migrate_storage()
    if args.command == "history":
        if args.limit < 1:
            raise CoordinatorError("--limit must be positive")
        state = coord.show()
        if args.attempt is None:
            rows = state["events"]
        else:
            if args.attempt not in state["attempts"]:
                raise CoordinatorError(f"Unknown attempt: {args.attempt}")
            rows = state["attempts"][args.attempt]["rounds"]
        return [row for row in rows if row["round"] > args.after][-args.limit:]
    if args.command == "rebuild-queue":
        return coord.rebuild_queue()
    raise CoordinatorError(f"Unknown command: {args.command}")


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        result = _run(args)
    except CoordinatorError as exc:
        parser.error(str(exc))
        return 2
    except (OSError, ImportError, AttributeError, TypeError, ValueError) as exc:
        print(f"coordinator error: {exc}", file=sys.stderr)
        return 1
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
