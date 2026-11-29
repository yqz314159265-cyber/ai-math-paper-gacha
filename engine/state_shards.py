"""Lossless, content-addressed sharding adapter for coordinator PORTFOLIO state.

Disk form keeps a ranked scout preview, the last history chunk, and receipt
summaries visible. `hydrate_portfolio` restores the exact ordinary dictionary
before any coordinator validation or decision logic runs.
"""
from __future__ import annotations

import gzip
import hashlib
import io
import json
import os
import tempfile
from pathlib import Path
from typing import Any, Callable

FORMAT = "portfolio-state-shards-v1"
DISK_VERSION = 2
CHUNK_SIZE = 3
SCOUT_PREVIEW = 3
MAX_RAW = 128 * 1024 * 1024
MAX_GZIP = 32 * 1024 * 1024
MARKER = "__portfolio_shard__"


class ShardError(ValueError):
    pass


def _walk_ref_objects(disk_state: dict[str, Any], portfolio_path: Path | None = None) -> list[dict[str, Any]]:
    refs: list[dict[str, Any]] = []
    header = disk_state.get("_state_shards", {})
    manifest = header
    if isinstance(header, dict) and isinstance(header.get("ref"), dict) and portfolio_path is not None:
        refs.append(header["ref"])
        manifest = ShardStore(portfolio_path).get(header["ref"])
    snap = manifest.get("scout_snapshot", {})
    if isinstance(snap.get("ref"), dict):
        refs.append(snap["ref"])
    for meta in manifest.get("chunks", {}).values():
        refs.extend(ref for ref in meta.get("refs", []) if isinstance(ref, dict))
    for row in manifest.get("snapshot_history", []):
        if isinstance(row, dict) and isinstance(row.get("ref"), dict):
            refs.append(row["ref"])
    for rows in manifest.get("receipt_history", {}).values():
        for row in rows:
            if isinstance(row, dict) and isinstance(row.get("ref"), dict):
                refs.append(row["ref"])
    for rows in manifest.get("draw_history", {}).values():
        for row in rows:
            if isinstance(row, dict) and isinstance(row.get("ref"), dict):
                refs.append(row["ref"])
    for record in disk_state.get("attempts", {}).values():
        receipt = record.get("audit_receipt") if isinstance(record, dict) else None
        if isinstance(receipt, dict) and isinstance(receipt.get("ref"), dict):
            refs.append(receipt["ref"])
        draw = record.get("draw") if isinstance(record, dict) else None
        if isinstance(draw, dict) and isinstance(draw.get("ref"), dict):
            refs.append(draw["ref"])
    return refs


def _walk_refs(disk_state: dict[str, Any], portfolio_path: Path | None = None) -> set[str]:
    header = disk_state.get("_state_shards", {})
    manifest_hash = header.get("ref", {}).get("sha256") if isinstance(header, dict) else None
    return {ref["sha256"] for ref in _walk_ref_objects(disk_state, portfolio_path)
            if ref.get("sha256") != manifest_hash}


def canonical_bytes(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def _gzip(raw: bytes) -> bytes:
    out = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=out, mtime=0, compresslevel=9) as stream:
        stream.write(raw)
    return out.getvalue()


class ShardStore:
    def __init__(self, portfolio_path: Path):
        self.portfolio_path = Path(portfolio_path).resolve()
        self.state_dir = self.portfolio_path.parent
        self.root = self.state_dir / "history-shards"

    def _path(self, digest: Any) -> Path:
        if not isinstance(digest, str) or len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
            raise ShardError("malformed history shard digest")
        if self.root.is_symlink():
            raise ShardError("history shard directory cannot be a symlink")
        return self.root / (digest + ".json.gz")

    def put(self, value: Any) -> dict[str, Any]:
        raw = canonical_bytes(value)
        if len(raw) > MAX_RAW:
            raise ShardError("history shard exceeds raw size limit")
        digest = hashlib.sha256(raw).hexdigest()
        payload = _gzip(raw)
        if len(payload) > MAX_GZIP:
            raise ShardError("history shard exceeds compressed size limit")
        path = self._path(digest)
        self.root.mkdir(parents=True, exist_ok=True)
        if self.root.is_symlink():
            raise ShardError("history shard directory cannot be a symlink")
        if path.exists():
            self.get({"sha256": digest, "raw_bytes": len(raw)})
        else:
            fd, temp_name = tempfile.mkstemp(prefix=".incoming-", suffix=".tmp", dir=self.root)
            try:
                with os.fdopen(fd, "wb") as stream:
                    stream.write(payload)
                    stream.flush()
                    os.fsync(stream.fileno())
                try:
                    # On the coordinator's Windows deployment os.rename refuses to
                    # replace an existing target. If another writer won, verify it.
                    os.rename(temp_name, path)
                except FileExistsError:
                    self.get({"sha256": digest, "raw_bytes": len(raw)})
            finally:
                try:
                    os.unlink(temp_name)
                except FileNotFoundError:
                    pass
            if os.name != "nt":
                dfd = os.open(self.root, os.O_RDONLY)
                try:
                    os.fsync(dfd)
                finally:
                    os.close(dfd)
        ref = {"sha256": digest}
        # A reference is returned only after the immutable target is readable.
        self.get(ref)
        return ref

    def get(self, ref: Any) -> Any:
        if not isinstance(ref, dict):
            raise ShardError("malformed history shard reference")
        digest = ref.get("sha256")
        path = self._path(digest)
        if ref.get("path", f"history-shards/{digest}.json.gz") != f"history-shards/{digest}.json.gz" or ref.get("encoding", "gzip-json-v1") != "gzip-json-v1":
            raise ShardError("history shard path does not match digest")
        if path.is_symlink() or not path.is_file():
            raise ShardError(f"history shard missing or unsafe: {path}")
        compressed = path.read_bytes()
        if len(compressed) > MAX_GZIP:
            raise ShardError("history shard exceeds compressed size limit")
        try:
            with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as stream:
                raw = stream.read(MAX_RAW + 1)
                if len(raw) > MAX_RAW or stream.read(1):
                    raise ShardError("history shard exceeds decompression limit")
        except (OSError, EOFError, gzip.BadGzipFile) as exc:
            raise ShardError(f"history shard gzip is corrupt: {exc}") from exc
        if hashlib.sha256(raw).hexdigest() != digest:
            raise ShardError("history shard digest mismatch")
        try:
            value = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ShardError(f"history shard is invalid JSON: {exc}") from exc
        if canonical_bytes(value) != raw:
            raise ShardError("history shard JSON is not canonical")
        return value


def _chunks_for_disk(items: list[Any], store: ShardStore) -> tuple[list[dict[str, Any]], list[Any]]:
    # Archive only complete, fixed-size chunks and keep the final chunk live.
    # Appending one event therefore adds at most one small immutable chunk and
    # never rewrites the earlier history.
    archived_count = max(0, ((len(items) - 1) // CHUNK_SIZE) * CHUNK_SIZE) if items else 0
    refs = [store.put(items[i:i + CHUNK_SIZE]) for i in range(0, archived_count, CHUNK_SIZE)]
    return refs, items[archived_count:]


def _chunks_for_disk_reusing(items: list[Any], store: ShardStore,
                             previous_refs: list[dict[str, Any]]) -> tuple[list[dict[str, Any]], list[Any]]:
    archived_count = max(0, ((len(items) - 1) // CHUNK_SIZE) * CHUNK_SIZE) if items else 0
    refs: list[dict[str, Any]] = []
    for i in range(0, archived_count, CHUNK_SIZE):
        part = items[i:i + CHUNK_SIZE]
        old_index = i // CHUNK_SIZE
        if old_index < len(previous_refs):
            old_ref = previous_refs[old_index]
            try:
                if store.get(old_ref) == part:
                    refs.append(old_ref)
                    continue
            except ShardError:
                # A bad referenced object is not silently replaced; propagating
                # the error prevents a fresh portfolio from masking corruption.
                raise
        refs.append(store.put(part))
    return refs, items[archived_count:]


def _snapshot_preview(snapshot: list[Any]) -> list[dict[str, Any]]:
    rows = sorted(snapshot, key=lambda row: (-float(row.get("score", 0)), str(row.get("id", ""))))[:SCOUT_PREVIEW]
    fields = ("id", "name", "tier", "score", "snapshot_round")
    return [{key: row[key] for key in fields if key in row} for row in rows]


def _history_summary(value: Any) -> dict[str, Any]:
    if not isinstance(value, dict):
        return {"type": type(value).__name__}
    keep = ("receipt_version", "status", "classification", "claim_id", "source_name",
            "target_name", "target_module", "upstream_revision", "lake_build_exit",
            "manifest_path", "manifest_sha256", "audit_inputs_sha256", "relation")
    summary = {key: value[key] for key in keep if key in value}
    axiom = value.get("axiom_audit")
    if isinstance(axiom, dict):
        summary["axiom_audit"] = {k: axiom[k] for k in ("status", "report_count", "axiom_count", "axioms") if k in axiom}
    summary["shard_note"] = "full receipt is stored in an immutable history shard"
    return summary


def _draw_summary(value: Any) -> dict[str, Any]:
    if not isinstance(value, dict):
        raise ShardError("draw record must be an object")
    keep = ("draw_protocol", "round", "snapshot_round", "selected_id", "selected_index",
            "candidate_shortlist_sha256", "shortlist_sha256", "pool_size",
            "preferred_pool_size", "preference_rule_version", "preference_reason")
    return {**{key: value[key] for key in keep if key in value},
            "shard_note": "full draw transcript is stored in an immutable history shard"}


def shard_portfolio(full_state: dict[str, Any], portfolio_path: Path) -> dict[str, Any]:
    """Return compact disk state; never mutates the full in-memory state."""
    store = ShardStore(portfolio_path)
    disk = json.loads(json.dumps(full_state, ensure_ascii=False))
    previous: dict[str, Any] = {}
    source_path = Path(portfolio_path)
    if source_path.is_file():
        try:
            previous = json.loads(source_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            previous = {}
    old_manifest = previous.get("_state_shards", {}) if isinstance(previous, dict) else {}
    if isinstance(old_manifest, dict) and old_manifest.get("format") == FORMAT and isinstance(old_manifest.get("ref"), dict):
        old_manifest = store.get(old_manifest["ref"])
    if not isinstance(old_manifest, dict) or old_manifest.get("format") != FORMAT:
        old_manifest = {}
    manifest: dict[str, Any] = {"format": FORMAT, "source_version": full_state.get("version"),
                                "chunks": {}, "scout_snapshot": None,
                                "snapshot_history": list(old_manifest.get("snapshot_history", [])),
                                "receipt_history": copy_json(old_manifest.get("receipt_history", {})),
                                "draw_history": copy_json(old_manifest.get("draw_history", {}))}

    snapshot = full_state.get("scout_snapshot", [])
    if not isinstance(snapshot, list):
        raise ShardError("scout_snapshot must be a list")
    old_snapshot = old_manifest.get("scout_snapshot")
    snapshot_ref = None
    if isinstance(old_snapshot, dict) and isinstance(old_snapshot.get("ref"), dict):
        old_ref_candidate = old_snapshot["ref"]
        if store.get(old_ref_candidate) == snapshot:
            snapshot_ref = old_ref_candidate
    if snapshot_ref is None:
        snapshot_ref = store.put(snapshot)
    if isinstance(old_snapshot, dict) and isinstance(old_snapshot.get("ref"), dict):
        old_ref = old_snapshot["ref"]
        if old_ref.get("sha256") != snapshot_ref["sha256"]:
            old_history = manifest["snapshot_history"]
            if not any(isinstance(row, dict) and row.get("ref", {}).get("sha256") == old_ref.get("sha256") for row in old_history):
                old_history.append({"ref": old_ref, "total_count": old_snapshot.get("total_count")})
    preview = _snapshot_preview(snapshot)
    disk["scout_snapshot"] = preview
    manifest["scout_snapshot"] = {"ref": snapshot_ref, "preview_count": len(preview), "total_count": len(snapshot)}

    for field in ("events",):
        rows = full_state.get(field, [])
        if not isinstance(rows, list):
            raise ShardError(f"{field} must be a list")
        prior_meta = old_manifest.get("chunks", {}).get(field, {})
        refs, live = _chunks_for_disk_reusing(rows, store, prior_meta.get("refs", []))
        disk[field] = live
        manifest["chunks"][field] = {"refs": refs, "live_count": len(live), "total_count": len(rows)}

    attempts = full_state.get("attempts", {})
    if not isinstance(attempts, dict):
        raise ShardError("attempts must be an object")
    for attempt_id, record in attempts.items():
        if not isinstance(record, dict):
            continue
        if "rounds" in record:
            rounds = record["rounds"]
            if not isinstance(rounds, list):
                raise ShardError(f"attempt {attempt_id} rounds must be a list")
            round_key = f"attempts/{attempt_id}/rounds"
            prior_meta = old_manifest.get("chunks", {}).get(round_key, {})
            refs, live = _chunks_for_disk_reusing(rounds, store, prior_meta.get("refs", []))
            disk["attempts"][attempt_id]["rounds"] = live
            if refs:
                manifest["chunks"][round_key] = {
                    "refs": refs, "live_count": len(live), "total_count": len(rounds)}
        old_record = previous.get("attempts", {}).get(attempt_id, {}) if isinstance(previous, dict) else {}
        receipt = record.get("audit_receipt")
        if isinstance(receipt, dict):
            old_receipt = old_record.get("audit_receipt") if isinstance(old_record, dict) else None
            ref = None
            if isinstance(old_receipt, dict) and old_receipt.get(MARKER) == "receipt-v1" and isinstance(old_receipt.get("ref"), dict):
                old_receipt_ref = old_receipt["ref"]
                if store.get(old_receipt_ref) == receipt:
                    ref = old_receipt_ref
            if ref is None:
                ref = store.put(receipt)
            prior = manifest["receipt_history"].setdefault(attempt_id, [])
            if isinstance(old_receipt, dict) and old_receipt.get(MARKER) == "receipt-v1":
                old_ref = old_receipt.get("ref")
                if isinstance(old_ref, dict) and old_ref.get("sha256") != ref.get("sha256"):
                    if not any(isinstance(row, dict) and row.get("ref", {}).get("sha256") == old_ref.get("sha256") for row in prior):
                        prior.append({"ref": old_ref, "summary": old_receipt.get("summary", {})})
            disk["attempts"][attempt_id]["audit_receipt"] = {
                MARKER: "receipt-v1", "ref": ref, "summary": _history_summary(receipt)}
        draw = record.get("draw")
        if isinstance(draw, dict):
            old_draw = old_record.get("draw") if isinstance(old_record, dict) else None
            draw_ref = None
            if isinstance(old_draw, dict) and old_draw.get(MARKER) == "draw-v1" and isinstance(old_draw.get("ref"), dict):
                old_ref = old_draw["ref"]
                if store.get(old_ref) == draw:
                    draw_ref = old_ref
            if draw_ref is None:
                draw_ref = store.put(draw)
            prior_draws = manifest["draw_history"].setdefault(attempt_id, [])
            if isinstance(old_draw, dict) and old_draw.get(MARKER) == "draw-v1":
                old_ref = old_draw.get("ref")
                if isinstance(old_ref, dict) and old_ref.get("sha256") != draw_ref.get("sha256"):
                    if not any(isinstance(row, dict) and row.get("ref", {}).get("sha256") == old_ref.get("sha256") for row in prior_draws):
                        prior_draws.append({"ref": old_ref, "summary": old_draw.get("summary", {})})
            disk["attempts"][attempt_id]["draw"] = {MARKER: "draw-v1", "ref": draw_ref,
                                                       "summary": _draw_summary(draw)}

    disk["_state_shards"] = {"format": FORMAT, "ref": store.put(manifest)}
    # Force older coordinator binaries to reject compact disk state instead of
    # silently treating previews and history tails as complete data.
    disk["version"] = DISK_VERSION
    return disk


def copy_json(value: Any) -> Any:
    return json.loads(json.dumps(value, ensure_ascii=False))


def hydrate_portfolio(disk_state: dict[str, Any], portfolio_path: Path) -> dict[str, Any]:
    """Restore a disk portfolio to the exact ordinary in-memory state shape."""
    shard_header = disk_state.get("_state_shards")
    if shard_header is None:
        return disk_state  # Legacy unsharded portfolios remain readable.
    if not isinstance(shard_header, dict) or shard_header.get("format") != FORMAT:
        raise ShardError("unsupported portfolio shard manifest")
    store = ShardStore(portfolio_path)
    manifest = store.get(shard_header.get("ref"))
    if not isinstance(manifest, dict) or manifest.get("format") != FORMAT:
        raise ShardError("unsupported content-addressed portfolio manifest")
    full = json.loads(json.dumps(disk_state, ensure_ascii=False))
    full.pop("_state_shards")
    source_version = manifest.get("source_version")
    if type(source_version) is not int:
        raise ShardError("portfolio shard manifest has no valid source state version")
    full["version"] = source_version

    snap_meta = manifest.get("scout_snapshot")
    if not isinstance(snap_meta, dict):
        raise ShardError("portfolio shard manifest has no scout snapshot reference")
    snapshot = store.get(snap_meta.get("ref"))
    preview = _snapshot_preview(snapshot)
    if full.get("scout_snapshot") != preview or snap_meta.get("preview_count") != len(preview) or snap_meta.get("total_count") != len(snapshot):
        raise ShardError("live scout preview does not match its immutable full snapshot")
    full["scout_snapshot"] = snapshot
    for row in manifest.get("snapshot_history", []):
        if not isinstance(row, dict):
            raise ShardError("snapshot history marker is malformed")
        archived_snapshot = store.get(row.get("ref"))
        if row.get("total_count") != len(archived_snapshot) or not isinstance(archived_snapshot, list):
            raise ShardError("archived snapshot marker does not match immutable payload")

    chunks = manifest.get("chunks")
    if not isinstance(chunks, dict):
        raise ShardError("portfolio chunk manifest is malformed")
    for key, meta in chunks.items():
        if not isinstance(meta, dict) or not isinstance(meta.get("refs"), list):
            raise ShardError(f"chunk metadata is malformed for {key}")
        values: list[Any] = []
        for ref in meta["refs"]:
            part = store.get(ref)
            if not isinstance(part, list) or len(part) != CHUNK_SIZE:
                raise ShardError(f"history chunk for {key} is not a full {CHUNK_SIZE}-item list")
            values.extend(part)
        if key == "events":
            live = full.get("events")
            setter = lambda value: full.__setitem__("events", value)
        elif key.startswith("attempts/") and key.endswith("/rounds"):
            attempt_id = key[len("attempts/"):-len("/rounds")]
            if attempt_id not in full.get("attempts", {}):
                raise ShardError(f"history points to missing attempt {attempt_id}")
            live = full["attempts"][attempt_id].get("rounds")
            setter = lambda value, aid=attempt_id: full["attempts"][aid].__setitem__("rounds", value)
        else:
            raise ShardError(f"unknown sharded history path {key!r}")
        if not isinstance(live, list) or meta.get("live_count") != len(live) or meta.get("total_count") != len(values) + len(live):
            raise ShardError(f"live history count mismatch for {key}")
        setter(values + live)

    for attempt_id, record in full.get("attempts", {}).items():
        if not isinstance(record, dict):
            continue
        for field, kind, summarize in (("audit_receipt", "receipt-v1", _history_summary),
                                       ("draw", "draw-v1", _draw_summary)):
            marker = record.get(field)
            if isinstance(marker, dict) and MARKER in marker:
                if marker.get(MARKER) != kind:
                    raise ShardError(f"attempt {attempt_id} has an unknown {field} shard marker")
                restored = store.get(marker.get("ref"))
                if summarize(restored) != marker.get("summary"):
                    raise ShardError(f"attempt {attempt_id} {field} summary differs from immutable payload")
                record[field] = restored
    receipt_history = manifest.get("receipt_history", {})
    if not isinstance(receipt_history, dict):
        raise ShardError("receipt history manifest is malformed")
    for attempt_id, rows in receipt_history.items():
        if attempt_id not in full.get("attempts", {}) or not isinstance(rows, list):
            raise ShardError(f"receipt history points to unknown attempt {attempt_id!r}")
        for row in rows:
            if not isinstance(row, dict):
                raise ShardError(f"receipt history row for {attempt_id} is malformed")
            receipt = store.get(row.get("ref"))
            if _history_summary(receipt) != row.get("summary"):
                raise ShardError(f"receipt history summary differs for {attempt_id}")
    draw_history = manifest.get("draw_history", {})
    if not isinstance(draw_history, dict):
        raise ShardError("draw history manifest is malformed")
    for attempt_id, rows in draw_history.items():
        if attempt_id not in full.get("attempts", {}) or not isinstance(rows, list):
            raise ShardError(f"draw history points to unknown attempt {attempt_id!r}")
        for row in rows:
            if not isinstance(row, dict):
                raise ShardError(f"draw history row for {attempt_id} is malformed")
            draw = store.get(row.get("ref"))
            if _draw_summary(draw) != row.get("summary"):
                raise ShardError(f"draw history summary differs for {attempt_id}")
    return full


def write_portfolio(path: Path, state: dict[str, Any], atomic_json: Callable[[Path, Any], None]) -> None:
    """Publish blobs first and the compact main portfolio last."""
    disk = shard_portfolio(state, path)
    atomic_json(path, disk)
