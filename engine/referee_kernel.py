"""Archive lossless native receipts for an independent review, sharing large inventories."""

import argparse
import hashlib
import json
import re
from pathlib import Path

import coordinator
from audit import _load_core

shared_fields = ("axiom_audit", "declaration_inventory", "kernel_replays")


def _record_path(root, attempt_id):
    if not re.fullmatch(r"[A-Za-z0-9_-]+", attempt_id):
        raise ValueError("Invalid attempt identifier")
    return root / "state" / "referee-kernel" / (attempt_id + ".json")


def _log_path(root, relative_path):
    path = (root / relative_path).resolve(strict=True)
    if not path.is_relative_to((root / "state/audits").resolve()) or not path.is_file():
        raise ValueError("Expected a tracked native audit transcript")
    return path


def _log_hash(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def check_transcript(text, receipt, parse_axioms):
    """Cross-check the published Lean output against the reconstructed native receipt."""
    header = "Raw #print axioms output:\n"
    if not text.startswith(header):
        raise ValueError("Missing raw Lean axiom transcript")
    raw, divider, locks = text[len(header):].partition("Source lock: ")
    if not divider:
        raise ValueError("Missing upstream source lock in transcript")
    lines = (divider + locks).splitlines()
    expected_lock = (f"Source lock: {receipt['source_revision']}:{receipt['source_path']} "
                     f"sha256={receipt['source_anchor_sha256']} -> {receipt['target_name']} "
                     f"({receipt['relation']})")
    if lines.count(expected_lock) != 1:
        raise ValueError("Transcript does not lock the exact candidate and polarity")
    trailer = re.fullmatch(
        r"Audit passed: lake build; (\d+) source claims; (\d+) axiom reports; (\d+) Lean files scanned; "
        r"(\d+) module-owned theorem constants inventoried\.", lines[-1])
    if not trailer or not all(line.startswith("Source lock: ") for line in lines[:-1]):
        raise ValueError("Invalid full build audit transcript")
    locked, reports, files, owned = map(int, trailer.groups())
    names = receipt["axiom_audit"]["reported_names"]
    if (locked != len(lines) - 1 or not files or reports != len(names)
            or owned != receipt["declaration_inventory"]["theorem_count"]
            or receipt["target_name"] not in names):
        raise ValueError("Transcript counts or target differ from the native receipt")
    errors = parse_axioms(raw, names)
    if errors:
        raise ValueError("Archived Lean axiom output rejected: " + errors[0])


def archive_receipt(root, attempt_id, source, log_path):
    root = Path(root).resolve()
    from referee_material import load_material

    path = _record_path(root, attempt_id)
    receipt = coordinator._read_receipt(Path(source))
    if receipt["receipt_version"] != 2:
        raise ValueError("Independent review requires a native-inventory audit")
    manifest = (root / receipt["manifest_path"]).resolve(strict=True)
    if not manifest.is_relative_to(root):
        raise ValueError("The source-lock manifest must be inside the project")
    def audited_tree():
        return coordinator._audit_inputs_digest(root, manifest, receipt["generated_probe_sha256"])
    if audited_tree() != receipt["audited_tree"]:
        raise ValueError("Cannot bind a historical audit to a changed working tree")
    material = load_material(root, attempt_id)
    if (material["claim"]["id"] != receipt["claim_id"]
            or receipt["target_file"] not in {r["path"] for r in material["material"]["candidate_lean"]}
            or audited_tree() != receipt["audited_tree"]):
        raise ValueError("Reviewed material changed while binding the native audit")
    shards = coordinator.STATE_SHARDS
    store = shards.ShardStore(root / "state/PORTFOLIO.json")
    summary = {k: value for k, value in receipt.items() if k not in shared_fields}
    refs = {key: store.put(receipt[key]) for key in shared_fields}
    record = {"archive_version": 1, "attempt_id": attempt_id, "receipt": summary, "shared": refs,
              "material_identity_sha256": material["material"]["identity_sha256"],
              "receipt_sha256": hashlib.sha256(shards.canonical_bytes(receipt)).hexdigest(),
              "transcript": log_path, "transcript_sha256": _log_hash(_log_path(root, log_path))}
    check_transcript(_log_path(root, log_path).read_text(encoding="utf-8"), receipt,
                     _load_core(Path(__file__).resolve().parents[1]).parse_axiom_output)
    if path.exists():
        previous = json.loads(path.read_text(encoding="utf-8"))
        if previous != record:
            previous_digest = hashlib.sha256(shards.canonical_bytes(previous)).hexdigest()
            coordinator.atomic_json(path.parent / "history" / attempt_id / (previous_digest + ".json"), previous)
    coordinator.atomic_json(path, record)
    if load_receipt(root, attempt_id) != receipt:
        raise ValueError("The review receipt did not round-trip exactly")
    return record


def load_receipt(root, attempt_id):
    root = Path(root).resolve()
    record = json.loads(_record_path(root, attempt_id).read_text(encoding="utf-8"))
    if (record["archive_version"] != 1 or record["attempt_id"] != attempt_id
            or not re.fullmatch(r"[a-f0-9]{64}", record.get("material_identity_sha256", ""))):
        raise ValueError("Incorrect review receipt envelope")
    log = _log_path(root, record["transcript"])
    if _log_hash(log) != record["transcript_sha256"]:
        raise ValueError("Review transcript hash mismatch")
    if set(record["shared"]) != set(shared_fields) or set(record["receipt"]).intersection(shared_fields):
        raise ValueError("Incorrect shared native-receipt fields")
    shards = coordinator.STATE_SHARDS
    store = shards.ShardStore(root / "state/PORTFOLIO.json")
    receipt = dict(record["receipt"])
    receipt.update({key: store.get(ref) for key, ref in record["shared"].items()})
    if hashlib.sha256(shards.canonical_bytes(receipt)).hexdigest() != record["receipt_sha256"]:
        raise ValueError("Native receipt hash mismatch")
    if receipt.get("receipt_version") != 2:
        raise ValueError("Missing native declaration inventory")
    coordinator.validate_kernel_receipt(receipt)
    core = _load_core(Path(__file__).resolve().parents[1])
    check_transcript(log.read_text(encoding="utf-8"), receipt, core.parse_axiom_output)
    return receipt

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    sub = parser.add_subparsers(dest="command", required=True)
    archive = sub.add_parser("archive", help="bind a completed native audit to its live reviewed inputs")
    archive.add_argument("--attempt", required=True)
    archive.add_argument("--receipt", type=Path, required=True)
    archive.add_argument("--transcript", required=True, help="root-relative raw audit log under state/audits")
    verify = sub.add_parser("verify", help="verify stored shards, raw axiom output and native receipt")
    verify.add_argument("--attempt", required=True)
    args = parser.parse_args()
    if args.command == "archive":
        record = archive_receipt(args.root, args.attempt, args.receipt, args.transcript)
        print(record["receipt_sha256"])
    else:
        receipt = load_receipt(args.root, args.attempt)
        print(f"{receipt['claim_id']} {receipt['relation']} {receipt['axiom_audit']['report_count']} reports")


if __name__ == "__main__":
    main()
