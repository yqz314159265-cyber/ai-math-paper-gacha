"""Fail-closed independent referee acceptance and read-only closure verification."""
from __future__ import annotations

import argparse
import hashlib
import importlib
import json
import re
import sys
from pathlib import Path
from typing import Any

LEDGER_REL = Path("state/referee-dispatch/run-ledger.json")
CHECKS = ("formalization_fidelity", "anti_vacuity", "prior_art", "kernel_reproducibility")
SEARCHES = ("OEIS", "arXiv", "MathOverflow", "tracker")
GRADES = {"Known-Formalized", "Novel-Candidate", "Statement-Bug"}
APPROVALS = {"approve", "blocked", "Statement-Bug", "veto"}
HEX = re.compile(r"^[0-9a-f]{64}$")


class RefereeGateError(ValueError):
    pass


def canonical_bytes(value: Any) -> bytes:
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")


def canonical_sha256(value: Any) -> str:
    return hashlib.sha256(canonical_bytes(value)).hexdigest()


def _json(path: Path) -> dict[str, Any]:
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise RefereeGateError(f"Cannot read referee artifact {path}: {exc}") from exc
    if not isinstance(value, dict):
        raise RefereeGateError(f"Expected a JSON object at {path}")
    return value


def review_path(root: Path, attempt_id: str) -> Path:
    if not re.fullmatch(r"[A-Za-z0-9_-]+", attempt_id):
        raise RefereeGateError("Invalid attempt identifier")
    path = root / "attempts" / attempt_id / "review.json"
    if (path.is_symlink() or path.parent.is_symlink() or not path.is_file()
            or not path.resolve(strict=True).is_relative_to(root.resolve(strict=True))):
        raise RefereeGateError(f"Missing safe per-claim referee artifact: {path}")
    return path


def _native(root: Path, attempt_id: str) -> tuple[dict[str, Any], str, str]:
    try:
        kernel = importlib.import_module("referee_kernel")
        receipt = kernel.load_receipt(root, attempt_id)
        envelope = _json(root / "state" / "referee-kernel" / f"{attempt_id}.json")
        digest = envelope.get("receipt_sha256")
    except (OSError, ImportError, ValueError, KeyError, TypeError) as exc:
        raise RefereeGateError(f"Canonical archived kernel receipt failed validation: {exc}") from exc
    if not isinstance(digest, str) or not HEX.fullmatch(digest):
        raise RefereeGateError("Canonical receipt envelope has no SHA-256")
    material_digest = envelope.get("material_identity_sha256")
    if not isinstance(material_digest, str) or not HEX.fullmatch(material_digest):
        raise RefereeGateError("Canonical receipt archive has no live material identity")
    return receipt, digest, material_digest


def _ledger_entry(root: Path, review: dict[str, Any], attempt_id: str) -> dict[str, Any]:
    ledger = _json(root / LEDGER_REL)
    if ledger.get("schema") != "referee-dispatch-v1" or not isinstance(ledger.get("reviewer_dispatches"), list):
        raise RefereeGateError("Unknown or malformed independent dispatch ledger")
    dispatch_id = review.get("dispatch_id")
    found = [row for row in ledger["reviewer_dispatches"]
             if isinstance(row, dict) and row.get("dispatch_id") == dispatch_id]
    if len(found) != 1:
        raise RefereeGateError("Reviewer dispatch must match exactly one ledger entry")
    row = found[0]
    attempt_rows = [candidate for candidate in ledger["reviewer_dispatches"]
                    if isinstance(candidate, dict) and candidate.get("attempt_id") == attempt_id]
    if not attempt_rows or attempt_rows[-1] is not row:
        raise RefereeGateError("A newer reviewer dispatch exists; prior reports cannot be replayed")
    identity_fields = ("attempt_id", "claim_id", "agent_run_id", "reviewer_id", "contributor_ids", "dispatched_utc")
    for field in identity_fields:
        if row.get(field) != review.get(field):
            raise RefereeGateError(f"Reviewer dispatch {field} differs from the actual run ledger")
    if row.get("review_sha256") != canonical_sha256(review):
        raise RefereeGateError("Completed reviewer run is not bound to these exact report bytes")
    if not isinstance(row.get("completed_utc"), str) or not row["completed_utc"].strip():
        raise RefereeGateError("Completed reviewer run lacks its completion time")
    if row.get("attempt_id") != attempt_id or row.get("status") != "completed":
        raise RefereeGateError("Reviewer was not independently dispatched and completed for this attempt")
    reviewer = row.get("reviewer_id")
    contributors = row.get("contributor_ids")
    if not isinstance(reviewer, str) or not reviewer.strip() or not isinstance(contributors, list) or not contributors:
        raise RefereeGateError("Dispatch ledger lacks reviewer or contributor identities")
    if not all(isinstance(x, str) and x.strip() for x in contributors) or reviewer in contributors:
        raise RefereeGateError("Reviewer must be disjoint from every contributor")
    independence = row.get("independence")
    if not isinstance(independence, str) or not independence.strip():
        raise RefereeGateError("Dispatch ledger lacks an independence rationale")
    archive = row.get("archive")
    archive_path = archive.get("path") if isinstance(archive, dict) else archive
    archive_digest = archive.get("sha256") if isinstance(archive, dict) else None
    expected_digest = canonical_sha256(review)
    expected_rel = f"state/referee-dispatch/decisions/{expected_digest}.json"
    if not isinstance(archive_path, str) or archive_path.replace("\\", "/") != expected_rel:
        raise RefereeGateError("Ledger must point to the immutable archive of the completed review")
    raw_path = root / archive_path
    decisions_dir = root / "state" / "referee-dispatch" / "decisions"
    if (raw_path.is_symlink() or decisions_dir.is_symlink()
            or decisions_dir.parent.is_symlink()):
        raise RefereeGateError("Review archive cannot be a symlink")
    path = raw_path.resolve(strict=True)
    if not path.is_relative_to((root / "state/referee-dispatch/decisions").resolve()):
        raise RefereeGateError("Review archive escaped its immutable decisions directory")
    archived = _json(path)
    if archived != review or path.stem != expected_digest or (archive_digest is not None and archive_digest != expected_digest):
        raise RefereeGateError("Archived final review digest or contents differ from the attested report")
    return row


def _verify_material(root: Path, attempt_id: str, review: dict[str, Any]) -> dict[str, Any]:
    try:
        module = importlib.import_module("referee_material")
        actual = module.verify_material(root, attempt_id, review)
    except (ImportError, AttributeError, OSError, ValueError, KeyError, TypeError) as exc:
        raise RefereeGateError(f"Live claim/source/candidate/build material verification failed: {exc}") from exc
    if not isinstance(actual, dict) or set(actual) != {"claim", "material"}:
        raise RefereeGateError("referee_material returned an unknown identity envelope")
    if review.get("claim") != actual["claim"] or review.get("material") != actual["material"]:
        raise RefereeGateError("review claim or material identity is stale or mismatched")
    return actual


def validate_review(root: str | Path, attempt_id: str, *, portfolio_record: dict[str, Any] | None = None,
                    for_application: bool = False) -> dict[str, Any]:
    """Validate one review against current source/material, dispatch ledger, and archived receipt.

    All evidence checks run before a review grade or veto is interpreted. Hashes
    bind bytes; the run ledger records dispatch identity but is not a cryptographic
    attestation of an AI provider's identity.
    """
    root = Path(root).resolve(strict=True)
    review = _json(review_path(root, attempt_id))
    if review.get("schema") != "referee-review-v1":
        raise RefereeGateError("Unknown referee review schema")
    narrative_digest = review.get("narrative_sha256")
    if narrative_digest is not None:
        if not isinstance(narrative_digest, str) or not HEX.fullmatch(narrative_digest):
            raise RefereeGateError("narrative_sha256 must be a lowercase SHA-256")
        narrative = root / "attempts" / attempt_id / "REFEREE.md"
        if narrative.is_symlink() or not narrative.is_file():
            raise RefereeGateError("Review narrative digest has no safe REFEREE.md artifact")
        normalized = narrative.read_bytes().replace(b"\r\n", b"\n").replace(b"\r", b"\n")
        # Keep all trailing spaces; only line-ending representation is normalized.
        if hashlib.sha256(normalized).hexdigest() != narrative_digest:
            raise RefereeGateError("REFEREE.md narrative changed after reviewer attestation")
    claim = review.get("claim")
    if not isinstance(claim, dict) or not all(isinstance(claim.get(k), str) and claim[k].strip()
                                              for k in ("id", "source_name", "source_path", "statement")):
        raise RefereeGateError("Review is missing its exact claim identity and primary statement")
    _ledger_entry(root, review, attempt_id)
    actual = _verify_material(root, attempt_id, review)
    receipt, receipt_sha, archived_material_sha = _native(root, attempt_id)
    pinned = review.get("pinned_source")
    if (not isinstance(pinned, dict) or pinned.get("commit") != claim.get("pinned_revision")
            or pinned.get("source_sha256") != claim.get("source_sha256")):
        raise RefereeGateError("Reviewer pin does not match the live pinned source identity")
    if actual["material"].get("identity_sha256") != archived_material_sha:
        raise RefereeGateError("Archived native receipt was issued for different candidate/build material")

    # Bind this review to the exact audited theorem and polarity, including for
    # Statement-Bug and other veto outcomes.
    if receipt.get("claim_id") != claim["id"] or review.get("claim_id") != claim["id"]:
        raise RefereeGateError("Review and canonical receipt claim IDs differ")
    if (receipt.get("source_name") != claim["source_name"]
            or receipt.get("source_path", "").replace("\\", "/") != claim["source_path"].replace("\\", "/")):
        raise RefereeGateError("Review claim source does not match the native kernel receipt")
    candidate_rows = actual["material"].get("candidate_lean")
    if (not isinstance(candidate_rows, list)
            or receipt.get("target_file") not in [row.get("path") for row in candidate_rows if isinstance(row, dict)]):
        raise RefereeGateError("Native receipt target is not one of the reviewed candidate Lean files")
    manifest_path = str(receipt.get("manifest_path", "")).replace("\\", "/")
    claim_manifest_rows = [row for row in actual["material"].get("build_inputs", [])
                           if isinstance(row, dict)
                           and str(row.get("path", "")).replace("\\", "/").startswith(manifest_path + "#")]
    if (not manifest_path or len(claim_manifest_rows) != 1
            or not claim_manifest_rows[0]["path"].endswith("#" + claim["id"])):
        raise RefereeGateError("Live material must bind the exact claim row from the receipt manifest")
    expected_revision = claim.get("pinned_revision")
    if expected_revision is not None and receipt.get("upstream_revision") != expected_revision:
        raise RefereeGateError("Receipt upstream revision differs from the reviewed source pin")
    if review.get("receipt_sha256") != receipt_sha:
        raise RefereeGateError("Review refers to a different or stale native receipt")
    relation_to_outcome = {"same": "solved", "negation": "disproved"}
    native_outcome = relation_to_outcome.get(receipt.get("relation"))
    if native_outcome is None or receipt.get("classification") != native_outcome:
        raise RefereeGateError("Native receipt relation and classification are inconsistent")
    if portfolio_record is not None:
        if portfolio_record.get("kernel_outcome") != native_outcome:
            raise RefereeGateError("Portfolio closure outcome differs from native receipt polarity")
        summary = portfolio_record.get("audit_receipt", {})
        for key in ("claim_id", "source_name", "source_path", "target_file", "target_name", "target_module",
                    "upstream_revision", "relation", "classification"):
            if summary.get(key) != receipt.get(key):
                raise RefereeGateError(f"Portfolio closure has a stale native receipt field: {key}")
        if portfolio_record.get("status") in {"solved", "disproved", "statement_bug"}:
            receipt_ref = portfolio_record.get("referee_kernel_receipt")
            if (not isinstance(receipt_ref, dict)
                    or receipt_ref.get("path") != f"state/referee-kernel/{attempt_id}.json"
                    or receipt_ref.get("receipt_sha256") != receipt_sha
                    or receipt_ref.get("material_identity_sha256") != archived_material_sha):
                raise RefereeGateError("Portfolio closure is missing its canonical referee receipt reference")

    statement = review.get("primary_math_statement")
    if (not isinstance(statement, dict) or not isinstance(statement.get("text"), str)
            or not statement["text"].strip() or statement.get("source_name") != claim["source_name"]
            or statement.get("source_path") != claim["source_path"]):
        raise RefereeGateError("Review needs the primary sourced mathematical statement")
    side = review.get("side_condition_tests")
    if not isinstance(side, list) or not side:
        raise RefereeGateError("Review needs explicit side-condition tests")
    for row in side:
        if (not isinstance(row, dict) or not isinstance(row.get("condition"), str) or not row["condition"].strip()
                or row.get("result") not in {"checked", "not_applicable"} or not row.get("evidence")):
            raise RefereeGateError("Malformed side-condition test")
    searches = review.get("prior_art_searches")
    if not isinstance(searches, dict) or set(searches) != set(SEARCHES):
        raise RefereeGateError("Prior-art checks must cover OEIS, arXiv, MathOverflow, and the project tracker")
    for name in SEARCHES:
        row = searches[name]
        if (not isinstance(row, dict) or row.get("status") not in {"searched", "not_applicable"}
                or not isinstance(row.get("query"), str) or not row["query"].strip()
                or not isinstance(row.get("results"), list)):
            raise RefereeGateError(f"Incomplete prior-art search: {name}")

    checks = review.get("checks")
    if not isinstance(checks, dict) or set(checks) != set(CHECKS):
        raise RefereeGateError("All four required referee criteria must be present")
    statuses: list[str] = []
    for name in CHECKS:
        row = checks[name]
        if (not isinstance(row, dict) or row.get("status") not in {"pass", "fail", "pending", "blocked"}
                or not isinstance(row.get("reason"), str) or not row["reason"].strip()):
            raise RefereeGateError(f"Unknown or incomplete referee criterion: {name}")
        statuses.append(row["status"])
    recommendation = review.get("signed_recommendation")
    if (not isinstance(recommendation, dict)
            or recommendation.get("reviewer_id") != review.get("reviewer_id")
            or recommendation.get("recommendation") not in APPROVALS
            or not isinstance(recommendation.get("rationale"), str) or not recommendation["rationale"].strip()
            or not isinstance(recommendation.get("attestation"), str) or not recommendation["attestation"].strip()):
        raise RefereeGateError("Missing reviewer-bound signed final recommendation")
    grade = review.get("grade")
    if grade not in GRADES:
        raise RefereeGateError("Unknown referee grade")
    bug = review.get("statement_bug")
    explicit_bug = (isinstance(bug, dict) and isinstance(bug.get("source_mismatch"), str)
                    and bool(bug["source_mismatch"].strip()) and isinstance(bug.get("evidence"), list)
                    and bool(bug["evidence"]))

    # All factual/provenance checks above run even on vetoes and Statement-Bug.
    if grade == "Statement-Bug" or recommendation["recommendation"] == "Statement-Bug":
        if checks["formalization_fidelity"]["status"] != "fail" or not explicit_bug:
            raise RefereeGateError("Statement-Bug requires a substantiated formalization/source mismatch")
        review_digest = canonical_sha256(review)
        if (not for_application and portfolio_record is not None
                and portfolio_record.get("status") == "statement_bug"):
            applied = portfolio_record.get("referee_review")
            if (not isinstance(applied, dict) or applied.get("decision") != "Statement-Bug"
                    or applied.get("review_sha256") != review_digest or applied.get("receipt_sha256") != receipt_sha
                    or applied.get("reviewer_id") != review["reviewer_id"]):
                raise RefereeGateError("Statement-Bug state lacks the matching coordinator-applied veto")
        return {"decision": "Statement-Bug", "grade": "Statement-Bug", "outcome": native_outcome,
                "reviewer_id": review["reviewer_id"], "dispatch_id": review["dispatch_id"],
                "review_sha256": review_digest, "receipt_sha256": receipt_sha,
                "receipt": receipt, "material_identity_sha256": archived_material_sha}
    if recommendation["recommendation"] in {"blocked", "veto"}:
        return {"decision": "Blocked", "grade": grade, "outcome": native_outcome,
                "reviewer_id": review["reviewer_id"], "dispatch_id": review["dispatch_id"],
                "review_sha256": canonical_sha256(review), "receipt_sha256": receipt_sha,
                "receipt": receipt, "material_identity_sha256": archived_material_sha}
    if "blocked" in statuses or "fail" in statuses:
        return {"decision": "Blocked", "grade": grade, "outcome": native_outcome,
                "reviewer_id": review["reviewer_id"], "dispatch_id": review["dispatch_id"],
                "review_sha256": canonical_sha256(review), "receipt_sha256": receipt_sha,
                "receipt": receipt, "material_identity_sha256": archived_material_sha}
    if "pending" in statuses:
        return {"decision": "Under-Review", "grade": grade, "outcome": native_outcome,
                "reviewer_id": review["reviewer_id"], "dispatch_id": review["dispatch_id"],
                "review_sha256": canonical_sha256(review), "receipt_sha256": receipt_sha,
                "receipt": receipt, "material_identity_sha256": archived_material_sha}
    if recommendation["recommendation"] != "approve" or any(s != "pass" for s in statuses):
        raise RefereeGateError("Review cannot be approved with incomplete or vetoed criteria")
    review_digest = canonical_sha256(review)
    if (not for_application and portfolio_record is not None
            and portfolio_record.get("status") in {"solved", "disproved"}):
        accepted = portfolio_record.get("referee_review")
        if (not isinstance(accepted, dict) or accepted.get("decision") != "approved"
                or accepted.get("review_sha256") != review_digest or accepted.get("receipt_sha256") != receipt_sha
                or accepted.get("reviewer_id") != review["reviewer_id"]
                or accepted.get("dispatch_id") != review["dispatch_id"]
                or accepted.get("grade") != grade or accepted.get("outcome") != native_outcome):
            raise RefereeGateError("Public closure lacks a coordinator-applied matching referee decision")
    return {"decision": "approved", "grade": grade, "outcome": native_outcome,
            "reviewer_id": review["reviewer_id"], "dispatch_id": review["dispatch_id"],
            "review_sha256": review_digest, "receipt_sha256": receipt_sha,
            "receipt": receipt, "material_identity_sha256": archived_material_sha}


def verify_public_closures(root: str | Path, state: dict[str, Any] | None = None) -> list[dict[str, Any]]:
    """Read-only verify every portfolio record publicly marked solved/disproved."""
    root = Path(root).resolve(strict=True)
    if state is None:
        import coordinator
        state = coordinator.load_state(root / "state" / "PORTFOLIO.json")
    if not isinstance(state, dict) or not isinstance(state.get("attempts"), dict):
        raise RefereeGateError("Malformed portfolio supplied for closure sweep")
    checked = []
    for attempt_id, record in sorted(state["attempts"].items()):
        if record.get("status") not in {"solved", "disproved", "statement_bug"}:
            continue
        result = validate_review(root, attempt_id, portfolio_record=record)
        if record["status"] == "statement_bug":
            if result["decision"] != "Statement-Bug" or record.get("validation_status") != "Statement-Bug":
                raise RefereeGateError(f"Statement-Bug {attempt_id} lacks its matching independent veto")
        elif result["decision"] != "approved" or result["outcome"] != record["status"]:
            raise RefereeGateError(f"Public closure {attempt_id} lacks an approved matching referee review")
        expected_label = {"solved": "Solved", "disproved": "Disproved", "statement_bug": "Statement-Bug"}[record["status"]]
        if record.get("validation_status") != expected_label:
            raise RefereeGateError(f"Public validation label for {attempt_id} does not match its closure")
        checked.append({"attempt_id": attempt_id, **compact_result(result)})
    return checked


def compact_result(result: dict[str, Any]) -> dict[str, Any]:
    """Keep command output and checkpoint logs small; full receipt remains internal to apply-review."""
    keys = ("decision", "grade", "outcome", "reviewer_id", "dispatch_id", "review_sha256",
            "receipt_sha256", "material_identity_sha256")
    return {key: result[key] for key in keys if key in result}


def verify_publication_reports(root: str | Path, state: dict[str, Any]) -> list[str]:
    """Check terminal report headers and adversarial-review grades for publication consistency."""
    root = Path(root).resolve(strict=True)
    checked: list[str] = []
    terminal = {"solved", "disproved", "statement_bug"}
    for attempt_id, record in sorted(state.get("attempts", {}).items()):
        if record.get("status") not in terminal:
            continue
        report = root / "attempts" / attempt_id / "REPORT.md"
        if report.is_symlink() or not report.is_file():
            raise RefereeGateError(f"Terminal attempt {attempt_id} has no safe public report")
        text = report.read_text(encoding="utf-8")
        head = "\n".join(text.splitlines()[:12])
        if "AI-Generated Math Gacha" not in head or "100% AI" not in head:
            raise RefereeGateError(f"Terminal report {attempt_id} is missing the AI project header")
        status_label = {"solved": "Solved", "disproved": "Disproved", "statement_bug": "Statement-Bug"}[record["status"]]
        if f"本仓验证状态 **{status_label}**" not in head:
            raise RefereeGateError(f"Terminal report {attempt_id} header status differs from the portfolio")
        marker = "## Adversarial Review"
        if text.count(marker) != 1:
            raise RefereeGateError(f"Terminal report {attempt_id} must have exactly one Adversarial Review section")
        section = text.split(marker, 1)[1].split("\n## ", 1)[0]
        match = re.search(r"(?:Grade|Originality grade|原创性分级)\s*[:：]\s*\*{0,2}([A-Za-z-]+)\*{0,2}", section)
        expected_grade = "Statement-Bug" if record["status"] == "statement_bug" else record.get("originality_grade")
        if not expected_grade or not match or match.group(1) != expected_grade:
            raise RefereeGateError(f"Terminal report {attempt_id} adversarial grade differs from portfolio state")
        checked.append(attempt_id)
    return checked


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--attempt", help="verify one review artifact")
    parser.add_argument("--verify-closures", action="store_true", help="read-only sweep of every public closure")
    parser.add_argument("--verify-publication", action="store_true", help="check terminal report headers and review grades")
    args = parser.parse_args(argv)
    try:
        if args.verify_closures or args.verify_publication:
            import coordinator
            state = coordinator.load_state(args.root.resolve() / "state" / "PORTFOLIO.json")
        if args.verify_closures:
            result = verify_public_closures(args.root)
            if args.verify_publication:
                result = {"closures": result, "reports": verify_publication_reports(args.root, state)}
        elif args.verify_publication:
            result = verify_publication_reports(args.root, state)
        elif args.attempt:
            result = compact_result(validate_review(args.root, args.attempt))
        else:
            parser.error("provide --attempt, --verify-closures, or --verify-publication")
        print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
        return 0
    except (RefereeGateError, OSError, ValueError) as exc:
        print(str(exc), file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
