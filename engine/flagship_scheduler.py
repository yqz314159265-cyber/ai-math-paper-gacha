"""Evidence-gated research rounds for the permanently assigned FibonacciPrimes seat.

This module is a staged sidecar. It never rewrites PORTFOLIO.json and keeps actual
research rounds separate from the coordinator's legacy event counter. Its small
index points to immutable per-round records and evidence files, so the whole
history is not rewritten on each update.
"""

from __future__ import annotations

import argparse
import contextlib
import datetime as dt
import gzip
import hashlib
import importlib
import importlib.util
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time
import uuid
from pathlib import Path
from typing import Any, Iterator


SCHEMA = 1
FLAGSHIP_ID = "FibonacciPrimes"
TARGET_ROOT = Path("attempts/FibonacciPrimes")
TARGET_MODULE_ROOT = "Gacha"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ACTIVE = {"assigned", "working", "blocked"}
THEOREM_RE = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)\b"
)
AXIOMS_RE = re.compile(
    r"(?m)^\s*'([^']+)' depends on axioms:\s*\[(.*?)\]\s*$", re.S
)
NO_AXIOMS_RE = re.compile(r"(?m)^\s*'([^']+)' does not depend on any axioms\s*$")


class RoundError(ValueError):
    pass


def utc_now() -> str:
    return dt.datetime.now(dt.timezone.utc).isoformat()


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    data = path.read_bytes()
    if path.suffix.lower() in {".lean", ".py", ".md", ".json", ".txt", ".log", ".toml"}:
        data = data.replace(b"\r\n", b"\n")
    return sha256_bytes(data)


def canonical_json(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True,
                      separators=(",", ":")).encode("utf-8")


def strip_lean_comments(source: str) -> str:
    """Mask line/nested block comments and strings so keywords there do not count."""
    out: list[str] = []
    i = depth = 0
    quoted = False
    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                depth += 1
                out.extend("  ")
                i += 2
            elif source.startswith("-/", i):
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif quoted:
            if source[i] == "\\":
                out.extend("  ")
                i += min(2, len(source) - i)
            elif source[i] == '"':
                quoted = False
                out.append(" ")
                i += 1
            else:
                out.append("\n" if source[i] == "\n" else " ")
                i += 1
        elif source.startswith("/-", i):
            depth = 1
            out.extend("  ")
            i += 2
        elif source.startswith("--", i):
            while i < len(source) and source[i] != "\n":
                out.append(" ")
                i += 1
        elif source[i] == '"':
            quoted = True
            out.append(" ")
            i += 1
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def project_files(project_root: Path) -> list[Path]:
    target = project_root / TARGET_ROOT
    if not target.is_dir():
        raise RoundError(f"Missing flagship source tree: {target}")
    return sorted(p for p in target.rglob("*.lean")
                  if p.is_file() and ".lake" not in p.parts)


def lexical_inventory(project_root: Path) -> dict[str, dict[str, Any]]:
    root = project_root.resolve()
    inventory: dict[str, dict[str, Any]] = {}
    for path in project_files(root):
        rel = path.relative_to(root).as_posix()
        clean = strip_lean_comments(path.read_text(encoding="utf-8"))
        names = [m.group(1) for line in clean.splitlines()
                 if (m := THEOREM_RE.match(line))]
        inventory[rel] = {"sha256": sha256_file(path), "lexical_theorems": names}
    return inventory


def read_json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RoundError(f"Cannot read JSON {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise RoundError(f"Expected JSON object in {path}")
    return value


def load_portfolio_snapshot(project_root: Path, portfolio_path: Path,
                            state_reader=None) -> dict[str, Any]:
    """Read through coordinator.load_state so transparent shards stay hydrated."""
    if state_reader is not None:
        return state_reader(portfolio_path)
    coordinator_path = project_root / "engine" / "coordinator.py"
    if coordinator_path.is_file():
        root_text = str(project_root.resolve())
        if root_text not in sys.path:
            sys.path.insert(0, root_text)
        try:
            module = importlib.import_module("engine.coordinator")
        except ImportError as exc:
            raise RoundError(f"Cannot load coordinator state adapter: {exc}") from exc
        return module.load_state(portfolio_path)
    # Isolated fixtures without an engine use the exact JSON snapshot interface.
    return read_json(portfolio_path)


def _audit_modules(project_root: Path):
    core_path = project_root / "scripts" / "audit.py"
    scanner_path = project_root / "engine" / "audit.py"
    if not core_path.is_file() or not scanner_path.is_file():
        raise RoundError("Canonical audit scanner is unavailable")
    modules = []
    for name, path in (("_flagship_core", core_path), ("_flagship_engine_audit", scanner_path)):
        spec = importlib.util.spec_from_file_location(name, path)
        if spec is None or spec.loader is None:
            raise RoundError(f"Cannot load canonical audit helper {path}")
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        modules.append(module)
    return modules[0], modules[1]


def canonical_declarations(project_root: Path) -> list[dict[str, Any]]:
    """Use the repository's declaration scanner for exact namespace/module ownership."""
    core, scanner = _audit_modules(project_root)
    paths = [p for p in core.lean_files(project_root / TARGET_ROOT)
             if ".lake" not in p.parts]
    declarations, problems = scanner.scan_declarations(core, paths, project_root)
    if problems:
        raise RoundError("Canonical declaration scan failed: " + "; ".join(problems[:8]))
    rows = []
    for item in declarations:
        path = Path(item["file"])
        rows.append({"name": item["name"],
                     "file": path.relative_to(project_root).as_posix(),
                     "line": item["line"], "kind": item["kind"],
                     "private": item["private"]})
    return rows


def canonical_axiom_problems(project_root: Path, output: str,
                             expected: str) -> list[str]:
    core_path = project_root / "scripts" / "audit.py"
    if not core_path.is_file():
        raise RoundError("Canonical axiom parser is unavailable")
    spec = importlib.util.spec_from_file_location("_flagship_core_axioms", core_path)
    if spec is None or spec.loader is None:
        raise RoundError(f"Cannot load canonical axiom parser {core_path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules["_flagship_core_axioms"] = module
    spec.loader.exec_module(module)
    return module.parse_axiom_output(output, [expected])


@contextlib.contextmanager
def _exclusive_lock(path: Path, timeout: float = 15.0) -> Iterator[None]:
    """Cross-platform one-byte advisory lock used only for this sidecar shard."""
    path.parent.mkdir(parents=True, exist_ok=True)
    stream = path.open("a+b")
    stream.seek(0, os.SEEK_END)
    if stream.tell() == 0:
        stream.write(b"0")
        stream.flush()
    started = time.monotonic()
    acquired = False
    try:
        if os.name == "nt":
            import msvcrt
            while True:
                try:
                    stream.seek(0)
                    msvcrt.locking(stream.fileno(), msvcrt.LK_NBLCK, 1)
                    acquired = True
                    break
                except OSError:
                    if time.monotonic() - started > timeout:
                        raise RoundError(f"Timed out waiting for ledger lock {path}")
                    time.sleep(0.05)
        else:
            import fcntl
            fcntl.flock(stream.fileno(), fcntl.LOCK_EX)
            acquired = True
        yield
    finally:
        try:
            if acquired and os.name == "nt":
                import msvcrt
                stream.seek(0)
                msvcrt.locking(stream.fileno(), msvcrt.LK_UNLCK, 1)
            elif acquired:
                import fcntl
                fcntl.flock(stream.fileno(), fcntl.LOCK_UN)
        finally:
            stream.close()


def atomic_write(path: Path, value: dict[str, Any]) -> None:
    data = json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True).encode("utf-8") + b"\n"
    atomic_write_bytes(path, data)


def atomic_write_bytes(path: Path, data: bytes) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, temp_name = tempfile.mkstemp(prefix=path.name + ".", suffix=".tmp", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temp_name, path)
    finally:
        if os.path.exists(temp_name):
            os.unlink(temp_name)


class Ledger:
    def __init__(self, path: str | Path):
        self.path = Path(path)
        self.lock_path = self.path.with_suffix(self.path.suffix + ".lock")

    def _load_unlocked(self) -> dict[str, Any]:
        if not self.path.exists():
            return {"schema": SCHEMA, "rounds": []}
        index = read_json(self.path)
        if index.get("schema") != SCHEMA or not isinstance(index.get("rounds"), list):
            raise RoundError("Unsupported or malformed research-round ledger")
        root = self.path.resolve().parent.parent
        rounds = []
        for entry in index["rounds"]:
            if not isinstance(entry, dict):
                raise RoundError("Malformed research-round index entry")
            if "record_path" not in entry:
                # One-way migration reader for the initially opened legacy inline record.
                if not isinstance(entry.get("flagship"), dict):
                    raise RoundError("Malformed legacy inline round record")
                rounds.append(entry)
                continue
            rel = Path(entry["record_path"])
            if rel.is_absolute() or ".." in rel.parts or "\\" in entry["record_path"]:
                raise RoundError("Research round record path must be repo-relative POSIX")
            path = root / rel
            if not path.is_file() or sha256_file(path) != entry.get("record_sha256"):
                raise RoundError(f"Research round record missing or hash mismatch: {entry['record_path']}")
            record = read_json(path)
            if record.get("number") != entry.get("number"):
                raise RoundError("Research round index/document number mismatch")
            rounds.append(record)
        return {"schema": SCHEMA, "rounds": rounds}

    def _persist_unlocked(self, data: dict[str, Any]) -> None:
        root = self.path.resolve().parent.parent
        migrations: list[dict[str, str]] = []
        if self.path.exists():
            old_bytes = self.path.read_bytes().replace(b"\r\n", b"\n")
            try:
                old_index = json.loads(old_bytes.decode("utf-8"))
            except (UnicodeDecodeError, json.JSONDecodeError):
                old_index = {}
            migrations = list(old_index.get("migrations", [])) if isinstance(old_index, dict) else []
            old_rounds = old_index.get("rounds", []) if isinstance(old_index, dict) else []
            if isinstance(old_rounds, list) and any(
                    isinstance(row, dict) and "record_path" not in row for row in old_rounds):
                old_digest = sha256_bytes(old_bytes)
                archive_rel = Path("state/research/migrations") / f"inline-ledger-{old_digest[:16]}.json"
                archive = root / archive_rel
                if archive.exists() and sha256_file(archive) != old_digest:
                    raise RoundError(f"Legacy ledger archive hash collision at {archive_rel.as_posix()}")
                if not archive.exists():
                    atomic_write_bytes(archive, old_bytes)
                migration = {"path": archive_rel.as_posix(), "sha256": old_digest}
                if migration not in migrations:
                    migrations.append(migration)
        entries = []
        for record in data["rounds"]:
            raw = (json.dumps(record, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")
            digest = sha256_bytes(raw)
            rel = Path("state/research/rounds") / f"round-{record['number']:04d}-{digest[:16]}.json"
            path = root / rel
            if path.exists():
                if sha256_file(path) != digest:
                    raise RoundError(f"Immutable round record collision at {rel.as_posix()}")
            else:
                atomic_write_bytes(path, raw)
            entries.append({"number": record["number"], "status": record["status"],
                            "record_path": rel.as_posix(), "record_sha256": digest})
        atomic_write(self.path, {"schema": SCHEMA, "rounds": entries,
                                 "migrations": migrations})

    def read(self) -> dict[str, Any]:
        with _exclusive_lock(self.lock_path):
            return self._load_unlocked()

    def update(self, fn):
        with _exclusive_lock(self.lock_path):
            data = self._load_unlocked()
            result = fn(data)
            self._persist_unlocked(data)
            return result

    def show(self) -> dict[str, Any]:
        return self.read()


def _git_head(project_root: Path) -> str:
    result = subprocess.run(["git", "rev-parse", "HEAD"], cwd=project_root,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            text=True, encoding="utf-8", errors="replace")
    if result.returncode:
        raise RoundError(f"Cannot capture git HEAD: {result.stderr.strip()}")
    return result.stdout.strip()


def capture_baseline(project_root: Path, portfolio_path: Path, action: str,
                     output: Path, state_reader=None, declaration_reader=None) -> dict[str, Any]:
    """Capture a prospective opening; this is a source snapshot, not proof credit."""
    if len(action.strip()) < 24:
        raise RoundError("opening action must describe a concrete research objective")
    portfolio = load_portfolio_snapshot(project_root, portfolio_path, state_reader)
    attempts = portfolio.get("attempts", {})
    flagship = attempts.get(FLAGSHIP_ID)
    if not isinstance(flagship, dict):
        raise RoundError(f"Portfolio has no {FLAGSHIP_ID} attempt")
    active_cards = []
    for attempt_id, record in sorted(attempts.items()):
        if attempt_id == FLAGSHIP_ID:
            continue
        if record.get("owner") and record.get("actual_status") in ACTIVE:
            active_cards.append({"id": attempt_id, "owner": record["owner"],
                                 "tier": record.get("tier"),
                                 "actual_status": record.get("actual_status")})
    declarations = (declaration_reader(project_root) if declaration_reader
                    else canonical_declarations(project_root))
    baseline = {
        "protocol": "fibonacci-flagship-opening-v1",
        "observed_utc": utc_now(),
        "base_commit": _git_head(project_root),
        "legacy_event": portfolio.get("round"),
        "flagship": FLAGSHIP_ID,
        "flagship_owner": flagship.get("owner"),
        "action": action.strip(),
        "other_active_cards": active_cards,
        "files": lexical_inventory(project_root),
        "declarations": declarations,
    }
    atomic_write(output, baseline)
    return baseline


def _check_baseline(project_root: Path, baseline: dict[str, Any], portfolio: dict[str, Any]) -> None:
    if baseline.get("flagship") != FLAGSHIP_ID or not isinstance(baseline.get("files"), dict):
        raise RoundError("Opening baseline is not a FibonacciPrimes source snapshot")
    try:
        captured_at = dt.datetime.fromisoformat(str(baseline["observed_utc"]))
    except (KeyError, ValueError) as exc:
        raise RoundError("Opening baseline lacks a valid observed_utc timestamp") from exc
    if captured_at.tzinfo is None or captured_at > dt.datetime.now(dt.timezone.utc) + dt.timedelta(minutes=1):
        raise RoundError("Opening timestamp is invalid or in the future")
    if baseline.get("base_commit") != _git_head(project_root):
        raise RoundError("Opening baseline commit differs from the current project HEAD")
    current = lexical_inventory(project_root)
    if current != baseline["files"]:
        raise RoundError("Flagship Lean sources changed after baseline capture; capture a new opening")


def _read_opening(path: Path) -> dict[str, Any]:
    try:
        raw = path.read_bytes()
        if path.suffix == ".gz":
            raw = gzip.decompress(raw)
        value = json.loads(raw.decode("utf-8"))
    except (OSError, gzip.BadGzipFile, EOFError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise RoundError(f"Cannot read archived opening {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise RoundError(f"Archived opening is not a JSON object: {path}")
    return value


def open_round(ledger: Ledger, project_root: Path, portfolio_path: Path,
               baseline_path: Path, owner: str | None = None,
               action: str | None = None, state_reader=None,
               declaration_reader=None) -> dict[str, Any]:
    root = project_root.resolve()
    portfolio = load_portfolio_snapshot(root, portfolio_path, state_reader)
    baseline = read_json(baseline_path)
    _check_baseline(root, baseline, portfolio)
    declarations = (declaration_reader(root) if declaration_reader
                    else canonical_declarations(root))
    baseline["declarations"] = declarations
    parallelism = int(portfolio.get("parallelism", 0))
    if parallelism < 3:
        raise RoundError("Cannot guarantee one T4 seat is at most one third of parallelism")
    hard_cap = min(2, parallelism // 3)
    flagship = portfolio.get("attempts", {}).get(FLAGSHIP_ID)
    if not isinstance(flagship, dict) or flagship.get("tier") != "T4":
        raise RoundError("The permanent FibonacciPrimes seat must remain a T4 attempt")
    actual_owner = str(flagship.get("owner") or "")
    if not actual_owner or flagship.get("actual_status") not in ACTIVE or flagship.get("status") != "open":
        raise RoundError("FibonacciPrimes must have a real active owner before opening a research round")
    seat = portfolio.get("flagship_seat")
    if not isinstance(seat, dict) or seat.get("id") != FLAGSHIP_ID or seat.get("owner") != actual_owner:
        raise RoundError("Reserve the persistent FibonacciPrimes seat in the coordinator before opening")
    if owner and owner != actual_owner:
        raise RoundError(f"Flagship owner is fixed as {actual_owner!r}, not {owner!r}")
    if baseline.get("flagship_owner") and baseline["flagship_owner"] != actual_owner:
        raise RoundError("Flagship owner changed after the prospective baseline")
    if action and action.strip() != baseline.get("action", "").strip():
        raise RoundError("Opening action differs from the captured prospective baseline")
    active = [r for r in portfolio.get("attempts", {}).values()
              if r.get("owner") and r.get("actual_status") in ACTIVE]
    hard = [r for r in active if r.get("status") == "open" and r.get("tier") in {"T3", "T4"}]
    if len(hard) > hard_cap or sum(r.get("id") == FLAGSHIP_ID for r in hard) != 1:
        raise RoundError("Active hard-task allocation violates the T3/T4 one-third cap")
    nonflag_cards = [
        {"id": aid, "owner": record["owner"], "tier": record.get("tier"),
         "actual_status": record.get("actual_status"), "logs": []}
        for aid, record in sorted(portfolio["attempts"].items())
        if aid != FLAGSHIP_ID and record.get("owner") and record.get("actual_status") in ACTIVE
    ]
    if not any(c["tier"] in {"T1", "T2"} for c in nonflag_cards):
        raise RoundError("No active T1/T2 sprint card is present to preserve alongside the flagship")
    opening_hash = sha256_file(baseline_path)

    def mutate(data):
        if any(r.get("status") != "complete" for r in data["rounds"]):
            raise RoundError("Previous flagship round is still pending; resolve it before opening another")
        if any(r.get("baseline_sha256") == opening_hash for r in data["rounds"]):
            raise RoundError("This prospective opening has already been used")
        number = (data["rounds"][-1]["number"] + 1) if data["rounds"] else 1
        opening_rel = Path("state/research/openings") / f"round-{number:04d}-opening.json.gz"
        opening_path = root / opening_rel
        if opening_path.exists():
            raise RoundError(f"Refusing to overwrite prior opening snapshot: {opening_rel.as_posix()}")
        compressed = gzip.compress(
            (json.dumps(baseline, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8"),
            mtime=0)
        atomic_write_bytes(opening_path, compressed)
        record = {
            "number": number,
            "status": "pending",
            "opened_utc": utc_now(),
            "legacy_event_at_capture": baseline.get("legacy_event"),
            "legacy_event_at_open": portfolio.get("round"),
            "parallelism_at_open": parallelism,
            "hard_cap": hard_cap,
            "flagship": {"attempt_id": FLAGSHIP_ID, "owner": actual_owner, "tier": "T4"},
            "action": baseline.get("action", ""),
            "baseline_path": opening_rel.as_posix(),
            "baseline_sha256": sha256_file(opening_path),
            "opening_input_sha256": opening_hash,
            "base_commit": baseline["base_commit"],
            "nonflagship_cards": nonflag_cards,
            "flagship_logs": [],
            "verification": None,
            "verification_attempts": [],
            "completed_utc": None,
        }
        data["rounds"].append(record)
        return record
    return ledger.update(mutate)


def _round(data: dict[str, Any], number: int) -> dict[str, Any]:
    for item in data["rounds"]:
        if item.get("number") == number:
            return item
    raise RoundError(f"Unknown research round {number}")


def _artifact(root: Path, supplied: str, opened_utc: str) -> tuple[str, str, int]:
    path = Path(supplied)
    if not path.is_absolute():
        path = root / path
    path = path.resolve(strict=True)
    try:
        rel = path.relative_to(root.resolve()).as_posix()
    except ValueError as exc:
        raise RoundError("Work artifact must be inside the project root") from exc
    if not path.is_file():
        raise RoundError(f"Work artifact is not a file: {path}")
    mtime_ns = path.stat().st_mtime_ns
    opened = dt.datetime.fromisoformat(opened_utc).timestamp()
    if mtime_ns / 1_000_000_000 < opened:
        raise RoundError("Work artifact must be created or updated after this research round opened")
    return rel, sha256_file(path), mtime_ns


def log_work(ledger: Ledger, project_root: Path, number: int, actor: str,
             action: str, artifact: str, status: str = "progress",
             card_id: str = FLAGSHIP_ID) -> dict[str, Any]:
    if len(" ".join(action.split())) < 24:
        raise RoundError("work log must state an actual action or result")
    if status not in {"progress", "blocked"}:
        raise RoundError("work status must be progress or blocked")
    opening = _round(ledger.read(), number)
    rel, digest, mtime_ns = _artifact(project_root, artifact, opening["opened_utc"])
    entry = {"at_utc": utc_now(), "actor": actor, "action": action.strip(),
             "artifact": rel, "artifact_sha256": digest,
             "artifact_mtime_ns": mtime_ns, "status": status}

    def mutate(data):
        record = _round(data, number)
        if record["status"] != "pending":
            raise RoundError("Cannot add work after round completion")
        artifact_path = Path(project_root).resolve() / rel
        if not artifact_path.is_file() or sha256_file(artifact_path) != digest:
            raise RoundError("Work artifact changed while its progress entry was being recorded")
        if card_id == FLAGSHIP_ID:
            if record.get("verification"):
                raise RoundError("Flagship source is frozen after theorem verification")
            if actor != record["flagship"]["owner"]:
                raise RoundError("Flagship work must be logged by the permanently assigned owner")
            record["flagship_logs"].append(entry)
        else:
            card = next((c for c in record["nonflagship_cards"] if c["id"] == card_id), None)
            if card is None or card["owner"] != actor:
                raise RoundError("Nonflagship log must match an active round card and its real owner")
            card["logs"].append(entry)
        return entry
    return ledger.update(mutate)


def _new_theorem(project_root: Path, baseline: dict[str, Any], theorem: str,
                 declaration_reader=None) -> tuple[Path, str]:
    if not theorem.startswith("MathGacha.") or not re.fullmatch(
            r"MathGacha\.[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*", theorem):
        raise RoundError("theorem must be a fully qualified MathGacha declaration name")
    baseline_names = {row["name"] for row in baseline.get("declarations", [])
                      if not row.get("private")}
    if theorem in baseline_names:
        raise RoundError(f"{theorem} existed at opening; historical proofs cannot earn this round")
    declarations = (declaration_reader(project_root) if declaration_reader
                    else canonical_declarations(project_root))
    matches = [row for row in declarations
               if row["name"] == theorem and not row.get("private")
               and row["file"].startswith(TARGET_ROOT.as_posix() + "/")]
    if len(matches) != 1:
        raise RoundError(f"Expected one public local declaration for {theorem}, found {len(matches)}")
    source = (project_root / matches[0]["file"]).resolve()
    try:
        rel = source.relative_to(project_root.resolve()).as_posix()
    except ValueError as exc:
        raise RoundError("New theorem source is outside the project root") from exc
    old_hash = baseline["files"].get(rel, {}).get("sha256")
    if old_hash == sha256_file(source):
        raise RoundError("The theorem source is byte-identical to its opening snapshot")
    return source, theorem.removeprefix("MathGacha.")


def _module_name(project_root: Path, source: Path) -> str:
    source_root = project_root / TARGET_ROOT
    rel = source.relative_to(source_root).with_suffix("")
    return ".".join(rel.parts)


def _imported_modules(project_root: Path) -> set[str]:
    source_root = project_root / TARGET_ROOT
    root_file = source_root / "Gacha.lean"
    if not root_file.is_file():
        raise RoundError(f"Missing umbrella module: {root_file}")
    seen: set[str] = set()
    stack = [("Gacha", root_file)]
    import_re = re.compile(r"(?m)^\s*import\s+([A-Za-z_][A-Za-z0-9_.]*)")
    while stack:
        module, path = stack.pop()
        if module in seen:
            continue
        seen.add(module)
        clean = strip_lean_comments(path.read_text(encoding="utf-8"))
        for imported in import_re.findall(clean):
            if imported not in seen:
                candidate = source_root.joinpath(*imported.split(".")).with_suffix(".lean")
                if candidate.is_file():
                    stack.append((imported, candidate))
    return seen


def parse_axiom_report(output: str, expected: str) -> list[str]:
    matches = []
    seen_names = []
    for match in NO_AXIOMS_RE.finditer(output):
        seen_names.append(match.group(1))
        matches.append((match.group(1), []))
    for match in AXIOMS_RE.finditer(output):
        seen_names.append(match.group(1))
        body = match.group(2).strip()
        axioms = [] if body in {"", "no axioms"} else [x.strip() for x in body.split(",") if x.strip()]
        matches.append((match.group(1), axioms))
    problems = []
    if seen_names.count(expected) != 1:
        problems.append(f"expected exactly one report for {expected}, got {seen_names.count(expected)}")
    for name, axioms in matches:
        if name != expected:
            problems.append(f"unexpected report for {name}")
        unknown = sorted(set(axioms) - ALLOWED_AXIOMS)
        if unknown:
            problems.append(f"{name}: unknown/disallowed axioms {unknown}")
    residue = NO_AXIOMS_RE.sub("", AXIOMS_RE.sub("", output))
    if residue.strip():
        problems.append("unrecognized #print axioms output: " + residue.strip()[:240])
    return problems


def _save_evidence(project_root: Path, directory: Path, stem: str, data: bytes) -> dict[str, str]:
    directory.mkdir(parents=True, exist_ok=True)
    path = directory / stem
    if path.exists():
        raise RoundError(f"Refusing to overwrite immutable evidence file {path}")
    data = data.replace(b"\r\n", b"\n")
    path.write_bytes(data)
    return {"path": path.relative_to(project_root).as_posix(), "sha256": sha256_file(path)}


def _check_live_seat(project_root: Path, portfolio_path: Path,
                     record: dict[str, Any], state_reader=None) -> None:
    state = load_portfolio_snapshot(project_root, portfolio_path, state_reader)
    seat = state.get("flagship_seat")
    attempt = state.get("attempts", {}).get(FLAGSHIP_ID, {})
    expected_owner = record["flagship"]["owner"]
    if (not isinstance(seat, dict) or seat.get("id") != FLAGSHIP_ID
            or seat.get("owner") != expected_owner
            or attempt.get("owner") != expected_owner or attempt.get("tier") != "T4"
            or attempt.get("status") != "open" or attempt.get("actual_status") not in ACTIVE):
        raise RoundError("The permanent flagship seat or active T4 owner changed during this round")


def verify_round(ledger: Ledger, project_root: Path, number: int, theorem: str,
                 lake: str = "lake", declaration_reader=None, axiom_parser=None,
                 portfolio_path: Path | None = None, state_reader=None) -> dict[str, Any]:
    root = project_root.resolve()
    state = ledger.read()
    record = _round(state, number)
    if record["status"] != "pending" or record.get("verification"):
        raise RoundError("Round is not awaiting its first theorem verification")
    _check_live_seat(root, portfolio_path or root / "state" / "PORTFOLIO.json",
                     record, state_reader)
    baseline_path = root / record["baseline_path"]
    if sha256_file(baseline_path) != record["baseline_sha256"]:
        raise RoundError("Opening baseline changed after the round opened")
    baseline = _read_opening(baseline_path)
    source, short_name = _new_theorem(root, baseline, theorem, declaration_reader)
    source_sha256 = sha256_file(source)
    module = _module_name(root, source)
    if module not in _imported_modules(root):
        raise RoundError(f"New module {module} is not imported by the Gacha umbrella")
    qualified = f"MathGacha.{short_name}"
    latest_flagship_log = next((entry for entry in reversed(record["flagship_logs"])
                                if entry.get("status") == "progress"
                                and entry.get("artifact") == source.relative_to(root).as_posix()
                                and entry.get("artifact_sha256") == sha256_file(source)), None)
    if latest_flagship_log is None:
        raise RoundError("Log this new theorem source as flagship progress before verification")

    evidence_dir = root / "state" / "research" / "evidence" / f"round-{number:04d}"
    evidence_dir.mkdir(parents=True, exist_ok=True)
    run_id = f"verify-{utc_now().replace(':', '').replace('-', '').replace('.', '')}-{uuid.uuid4().hex[:8]}"
    attempt = {"run_id": run_id, "started_utc": utc_now(), "theorem": qualified}

    def record_attempt(status: str, **details):
        logged = {**attempt, "status": status, **details}
        def mutate(data):
            current = _round(data, number)
            if current["status"] != "pending":
                raise RoundError("Round changed while a verification attempt was running")
            current.setdefault("verification_attempts", []).append(logged)
            return logged
        ledger.update(mutate)
        return logged

    build = subprocess.run([lake, "build"], cwd=root, text=True,
                           encoding="utf-8", errors="replace",
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    build_bytes = build.stdout.encode("utf-8")
    run_dir = evidence_dir / run_id
    build_ref = _save_evidence(root, run_dir, "lake-build.log", build_bytes)
    if build.returncode:
        record_attempt("build_failed", build_exit_code=build.returncode, build_log=build_ref)
        raise RoundError(f"lake build failed ({build.returncode}); log saved at {build_ref['path']}")

    probe_text = f"import Gacha\n#print axioms {qualified}\n"
    with tempfile.TemporaryDirectory(prefix="flagship-axioms-", dir=run_dir) as temp:
        probe = Path(temp) / "Axioms.lean"
        probe.write_text(probe_text, encoding="utf-8")
        probe_bytes = probe.read_bytes()
        result = subprocess.run([lake, "env", "lean", str(probe)], cwd=root,
                                text=True, encoding="utf-8", errors="replace",
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    probe_ref = _save_evidence(root, run_dir, "axiom-probe-source.txt", probe_bytes)
    output_ref = _save_evidence(root, run_dir, "axiom-probe.log", result.stdout.encode("utf-8"))
    if result.returncode:
        record_attempt("axiom_probe_failed", build_exit_code=build.returncode,
                       build_log=build_ref, probe_exit_code=result.returncode,
                       probe_source=probe_ref, axiom_output=output_ref)
        raise RoundError(f"Lean axiom probe failed ({result.returncode}); log saved at {output_ref['path']}")
    problems = (axiom_parser(result.stdout, [qualified]) if axiom_parser
                else canonical_axiom_problems(root, result.stdout, qualified))
    if problems:
        record_attempt("axiom_output_rejected", build_exit_code=build.returncode,
                       build_log=build_ref, probe_exit_code=result.returncode,
                       probe_source=probe_ref, axiom_output=output_ref,
                       problems=problems)
        raise RoundError("Axiom evidence rejected: " + "; ".join(problems))
    verification = {
        "verified_utc": utc_now(),
        "theorem": qualified,
        "module": module,
        "source": source.relative_to(root).as_posix(),
        "source_sha256": source_sha256,
        "build_exit_code": build.returncode,
        "build_log": build_ref,
        "probe_exit_code": result.returncode,
        "probe_source": probe_ref,
        "axiom_output": output_ref,
        "axioms": sorted({a.strip() for m in AXIOMS_RE.finditer(result.stdout)
                           for a in m.group(2).split(",") if a.strip() and a.strip() != "no axioms"}),
        "axiom_output_text": result.stdout,
    }
    if sha256_file(source) != source_sha256:
        raise RoundError("Theorem source changed while the build/axiom verification was running")
    def mutate(data):
        current = _round(data, number)
        if current["status"] != "pending" or current.get("verification"):
            raise RoundError("Round changed while build/axiom verification was running")
        current["verification"] = verification
        current.setdefault("verification_attempts", []).append(
            {**attempt, "status": "verified", "build_exit_code": build.returncode,
             "build_log": build_ref, "probe_exit_code": result.returncode,
             "probe_source": probe_ref, "axiom_output": output_ref})
        return verification
    return ledger.update(mutate)


def complete_round(ledger: Ledger, project_root: Path, number: int,
                   portfolio_path: Path | None = None, state_reader=None) -> dict[str, Any]:
    root = project_root.resolve()
    state_snapshot = ledger.read()
    opening = _round(state_snapshot, number)
    _check_live_seat(root, portfolio_path or root / "state" / "PORTFOLIO.json",
                     opening, state_reader)
    def mutate(data):
        record = _round(data, number)
        verification = record.get("verification")
        if not verification:
            raise RoundError("Cannot complete a round without fresh Lean theorem evidence")
        source = (root / verification["source"]).resolve(strict=True)
        if sha256_file(source) != verification["source_sha256"]:
            raise RoundError("Verified theorem source changed after its build and axiom check")
        for ref_key in ("build_log", "probe_source", "axiom_output"):
            ref = verification[ref_key]
            path = root / ref["path"]
            if not path.is_file() or sha256_file(path) != ref["sha256"]:
                raise RoundError(f"Verification evidence changed or disappeared: {path}")
        advancing = [card for card in record["nonflagship_cards"]
                     if card["tier"] in {"T1", "T2"}
                     and any(entry["status"] == "progress"
                             and (root / entry["artifact"]).is_file()
                             and sha256_file(root / entry["artifact"]) == entry["artifact_sha256"]
                             for entry in card["logs"])]
        if not advancing:
            raise RoundError("At least one independent T1/T2 card needs artifact-backed progress")
        if not any(entry.get("status") == "progress" for entry in record["flagship_logs"]):
            raise RoundError("Flagship owner has no progress log")
        record["status"] = "complete"
        record["completed_utc"] = utc_now()
        record["completion"] = {
            "theorem": verification["theorem"],
            "source_sha256": verification["source_sha256"],
            "evidence_sha256": verification["axiom_output"]["sha256"],
            "nonflagship_progress_cards": len(advancing),
        }
        return record
    return ledger.update(mutate)


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    capture = sub.add_parser("capture", help="capture a prospective source/worker opening")
    capture.add_argument("--root", type=Path, required=True)
    capture.add_argument("--portfolio", type=Path, required=True)
    capture.add_argument("--action", required=True)
    capture.add_argument("--out", type=Path, required=True)
    opening = sub.add_parser("open", help="open one actual research round from a captured baseline")
    opening.add_argument("--root", type=Path, required=True)
    opening.add_argument("--portfolio", type=Path, required=True)
    opening.add_argument("--baseline", type=Path, required=True)
    opening.add_argument("--ledger", type=Path, required=True)
    opening.add_argument("--owner")
    opening.add_argument("--action")
    log = sub.add_parser("log", help="log concrete artifact-backed progress")
    log.add_argument("--root", type=Path, required=True)
    log.add_argument("--ledger", type=Path, required=True)
    log.add_argument("--round", type=int, required=True)
    log.add_argument("--actor", required=True)
    log.add_argument("--card", default=FLAGSHIP_ID)
    log.add_argument("--action", required=True)
    log.add_argument("--artifact", required=True)
    log.add_argument("--status", choices=("progress", "blocked"), default="progress")
    verify = sub.add_parser("verify", help="run fresh lake build and #print axioms for a new theorem")
    verify.add_argument("--root", type=Path, required=True)
    verify.add_argument("--ledger", type=Path, required=True)
    verify.add_argument("--round", type=int, required=True)
    verify.add_argument("--theorem", required=True)
    verify.add_argument("--lake", default="lake")
    close = sub.add_parser("complete", help="close only after fresh proof and all sprint receipts")
    close.add_argument("--root", type=Path, required=True)
    close.add_argument("--ledger", type=Path, required=True)
    close.add_argument("--round", type=int, required=True)
    close.add_argument("--portfolio", type=Path, help="defaults to <root>/state/PORTFOLIO.json")
    show = sub.add_parser("show", help="show durable actual-round ledger")
    show.add_argument("--ledger", type=Path, required=True)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        if args.command == "capture":
            out = capture_baseline(args.root, args.portfolio, args.action, args.out)
        elif args.command == "open":
            ledger = Ledger(args.ledger)
            out = open_round(ledger, args.root, args.portfolio, args.baseline, args.owner, args.action)
        elif args.command == "log":
            out = log_work(Ledger(args.ledger), args.root, args.round, args.actor,
                           args.action, args.artifact, args.status, args.card)
        elif args.command == "verify":
            out = verify_round(Ledger(args.ledger), args.root, args.round, args.theorem, args.lake)
        elif args.command == "complete":
            out = complete_round(Ledger(args.ledger), args.root, args.round, args.portfolio)
        else:
            out = Ledger(args.ledger).show()
        print(json.dumps(out, ensure_ascii=False, indent=2, sort_keys=True))
        return 0
    except (RoundError, OSError, KeyError, TypeError, ValueError) as exc:
        print(f"flagship scheduler error: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
