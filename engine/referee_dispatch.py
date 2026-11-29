"""Record actual independent agent calls and bind each delivered opinion to its dispatch."""
import argparse
from datetime import datetime, timezone
import json
from pathlib import Path

import coordinator
from referee_gate import CHECKS, LEDGER_REL, SEARCHES, canonical_sha256, review_path


def read_ledger(root):
    path = root / LEDGER_REL
    if not path.exists():
        return {"schema": "referee-dispatch-v1", "reviewer_dispatches": []}
    ledger = json.loads(path.read_text(encoding="utf-8"))
    if ledger.get("schema") != "referee-dispatch-v1" or not isinstance(ledger.get("reviewer_dispatches"), list):
        raise ValueError("Invalid referee dispatch ledger")
    return ledger


def register(root, attempt_id, run_id, reviewer, contributors, dispatched_utc, independence):
    root = Path(root).resolve()
    if not all(isinstance(x, str) and x.strip() for x in [run_id, reviewer, independence, *contributors]):
        raise ValueError("Supply the real agent call, reviewer identity and independence statement")
    time = datetime.fromisoformat(dispatched_utc.replace("Z", "+00:00"))
    if time.utcoffset() is None:
        raise ValueError("Dispatch time must include its time zone")
    state_path = root / "state" / "PORTFOLIO.json"
    with coordinator.state_lock(state_path):
        state = coordinator.load_state(state_path)
        card = state["attempts"].get(attempt_id)
        allowed = {"pending_review", "statement_bug", "solved", "disproved"}
        if not card or card.get("status") not in allowed:
            raise ValueError("Submit an audited kernel candidate before independent review")
        claim_id = card.get("audit_receipt", {}).get("claim_id")
        if not claim_id:
            raise ValueError("This candidate has no native claim identity")
        owners = {event["owner"] for event in card.get("rounds", []) if event.get("owner")}
        final_contributors = sorted(owners.union(contributors))
        if not final_contributors or reviewer in final_contributors:
            raise ValueError("The reviewer must be separate from every recorded proof contributor")
    row = {"attempt_id": attempt_id, "claim_id": claim_id, "agent_run_id": run_id,
           "reviewer_id": reviewer, "contributor_ids": final_contributors,
           "dispatch_id": run_id + "/" + attempt_id, "dispatched_utc": dispatched_utc,
           "independence": independence, "status": "dispatched"}
    path = root / LEDGER_REL
    registered = None
    with coordinator.state_lock(path):
        ledger = read_ledger(root)
        for other in ledger["reviewer_dispatches"]:
            if other["dispatch_id"] == row["dispatch_id"]:
                if all(other.get(k) == v for k, v in row.items() if k != "status"):
                    registered = other
                    break
                raise ValueError("Conflicting identity for a previously recorded dispatch")
            if other["attempt_id"] == attempt_id and other["status"] == "dispatched":
                raise ValueError("A review for this candidate is already in progress")
        if registered is None:
            ledger["reviewer_dispatches"].append(row)
            coordinator.atomic_json(path, ledger)
            registered = row

    # Never hold the ledger lock while acquiring the portfolio lock. If the
    # ledger write succeeded but this state write failed, retry finds the same
    # immutable dispatch above and heals this withdrawal without appending it.
    with coordinator.state_lock(state_path):
        state = coordinator.load_state(state_path)
        card = state["attempts"].get(attempt_id)
        if not card or card.get("audit_receipt", {}).get("claim_id") != claim_id:
            raise ValueError("Attempt or audited claim changed during reviewer dispatch")
        current_status = card.get("status")
        if current_status in {"solved", "disproved", "statement_bug"}:
            applied = card.get("referee_review", {})
            if applied.get("dispatch_id") != registered["dispatch_id"]:
                history = card.setdefault("referee_review_history", [])
                receipt = card.get("audit_receipt", {})
                previous = {"status": current_status, "validation_status": card.get("validation_status"),
                            "originality_grade": card.get("originality_grade"),
                            "referee_review": card.get("referee_review"),
                            "receipt_summary": {key: receipt[key] for key in (
                                "claim_id", "target_file", "target_name", "target_module",
                                "manifest_sha256", "relation", "classification") if key in receipt}}
                history.append(previous)
                round_no = coordinator._begin_round(state, "New independent dispatch withdrew the prior public decision")
                card["status"] = "pending_review"
                card["validation_status"] = "Under-Review"
                card["review_status"] = "pending"
                card.pop("originality_grade", None)
                card["next_action"] = "新一轮独立复审已派出，原公开结论暂时撤回。"
                coordinator._append_attempt_event(
                    card, round_no, "New independent reviewer dispatched; previous public decision withdrawn",
                    details={"dispatch_id": registered["dispatch_id"],
                             "previous_status": current_status,
                             "previous_review_sha256": previous.get("referee_review", {}).get("review_sha256")})
                coordinator._commit(state_path, state_path.with_name("QUEUE.json"), state)
        elif current_status not in {"pending_review"}:
            raise ValueError("Attempt left reviewable state during reviewer dispatch")
    return registered


def prepare(root, attempt_id):
    from referee_material import load_material
    rows = [r for r in read_ledger(root)["reviewer_dispatches"] if r["attempt_id"] == attempt_id]
    if not rows or rows[-1]["status"] != "dispatched":
        raise ValueError("This candidate needs an active independent dispatch")
    row = rows[-1]
    review = {k: row[k] for k in ("attempt_id", "claim_id", "agent_run_id", "reviewer_id",
                                    "contributor_ids", "dispatch_id", "dispatched_utc")}
    review.update(load_material(root, attempt_id))
    envelope = json.loads((root / "state/referee-kernel" / (attempt_id + ".json")).read_text(encoding="utf-8"))
    from referee_kernel import load_receipt
    receipt = load_receipt(root, attempt_id)
    if (receipt["claim_id"] != row["claim_id"]
            or envelope["material_identity_sha256"] != review["material"]["identity_sha256"]):
        raise ValueError("The archived audit covers different material")
    review.update(schema="referee-review-v1", receipt_sha256=envelope["receipt_sha256"],
                  pinned_source={"commit": review["claim"]["pinned_revision"],
                                 "source_sha256": review["claim"]["source_sha256"]},
                  checks={name: {"status": "pending", "reason": ""} for name in CHECKS},
                  primary_math_statement={"text": "", "source_name": review["claim"]["source_name"],
                                          "source_path": review["claim"]["source_path"]},
                  side_condition_tests=[], prior_art_searches={name: {"query": "", "results": []}
                                                               for name in SEARCHES},
                  grade=None, signed_recommendation={"reviewer_id": row["reviewer_id"],
                      "recommendation": "pending", "rationale": "", "attestation": ""})
    return review


def finish(root, attempt_id, dispatch_id):
    """Run after the independent reviewer delivers the attested final artifact."""
    path = root / LEDGER_REL
    with coordinator.state_lock(path):
        ledger = read_ledger(root)
        rows = [r for r in ledger["reviewer_dispatches"] if r["attempt_id"] == attempt_id]
        if not rows or rows[-1]["dispatch_id"] != dispatch_id:
            raise ValueError("Completion does not match the latest actual dispatch")
        row = rows[-1]
        opinion = json.loads(review_path(root, attempt_id).read_text(encoding="utf-8"))
        for field in ("attempt_id", "claim_id", "agent_run_id", "reviewer_id", "contributor_ids",
                      "dispatch_id", "dispatched_utc"):
            if opinion.get(field) != row.get(field):
                raise ValueError("Returned opinion has mismatched " + field)
        signed = opinion.get("signed_recommendation", {})
        if (signed.get("reviewer_id") != row["reviewer_id"] or not signed.get("attestation")
                or not signed.get("rationale") or signed.get("recommendation") not in
                {"approve", "blocked", "veto", "Statement-Bug"}):
            raise ValueError("An attested independent final opinion is required")
        digest = canonical_sha256(opinion)
        archive = Path("state/referee-dispatch/decisions") / (digest + ".json")
        existing = root / archive
        if row["status"] == "completed" and row.get("review_sha256") != digest:
            raise ValueError("A finished review cannot be replaced. Record a fresh dispatch")
        if existing.exists():
            if canonical_sha256(json.loads(existing.read_text(encoding="utf-8"))) != digest:
                raise ValueError("Independent opinion archive hash mismatch")
        else:
            coordinator.atomic_json(existing, opinion)
        if row["status"] != "completed":
            row.update(status="completed", completed_utc=datetime.now(timezone.utc).isoformat(),
                       review_sha256=digest, archive=archive.as_posix())
            coordinator.atomic_json(path, ledger)
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    commands = parser.add_subparsers(dest="action", required=True)
    new = commands.add_parser("record", help="record the provider receipt of an actual isolated subagent call")
    new.add_argument("--attempt", required=True)
    new.add_argument("--run", required=True)
    new.add_argument("--reviewer", required=True)
    new.add_argument("--contributor", action="append", required=True)
    new.add_argument("--dispatched-utc", required=True)
    new.add_argument("--independence", required=True)
    draft = commands.add_parser("prepare", help="print the verified inputs and unsigned reviewer template")
    draft.add_argument("--attempt", required=True)
    done = commands.add_parser("finish", help="archive the returned final opinion and record its digest")
    done.add_argument("--attempt", required=True)
    done.add_argument("--dispatch", required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    if args.action == "record":
        row = register(root, args.attempt, args.run, args.reviewer, args.contributor,
                       args.dispatched_utc, args.independence)
    elif args.action == "prepare":
        row = prepare(root, args.attempt)
    else:
        row = finish(root, args.attempt, args.dispatch)
    print(json.dumps(row, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()
