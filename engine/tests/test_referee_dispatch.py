import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ENGINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ENGINE))
import coordinator
import referee_dispatch as dispatch
import referee_gate


class DispatchTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.state_path = self.root / "state" / "PORTFOLIO.json"
        self.coord = coordinator.Coordinator(self.state_path)
        self.coord.init(3, "pinned-upstream", 7)
        self.coord.register("demo", "T1", "Demo", "Formal/Demo.lean",
                            "A sufficiently substantive mathematical reason to investigate this claim.",
                            "Check the exact source declaration and prove a candidate result")
        self._set_terminal("solved")

    def _set_terminal(self, status):
        with coordinator.state_lock(self.state_path):
            state = coordinator.load_state(self.state_path)
            card = state["attempts"]["demo"]
            card.update({"status": status,
                         "validation_status": {"solved": "Solved", "disproved": "Disproved",
                                               "statement_bug": "Statement-Bug"}[status],
                         "review_status": "accepted" if status != "statement_bug" else "statement_bug",
                         "originality_grade": "Statement-Bug" if status == "statement_bug" else "Known-Formalized",
                         "kernel_outcome": "solved", "audit_status": "accepted",
                         "audit_receipt": {"claim_id": "Demo.main"},
                         "referee_review": {"decision": "approved" if status != "statement_bug" else "Statement-Bug",
                                             "review_sha256": "a" * 64, "reviewer_id": "old-reviewer",
                                             "dispatch_id": "old-run/demo"}})
            if not any(row.get("owner") == "solver" for row in card["rounds"]):
                card["rounds"].append({"round": state["round"], "owner": "solver", "action": "proof work"})
            coordinator._commit(self.state_path, self.state_path.with_name("QUEUE.json"), state)

    def register(self, reviewer="red", run="run1", when="2026-11-29T10:00:00Z"):
        return dispatch.register(self.root, "demo", run, reviewer, ["integrator"], when,
                                 "Independent call, no proof authorship")

    def card(self):
        return self.coord.show()["attempts"]["demo"]

    def ledger(self):
        return dispatch.read_ledger(self.root)

    def test_redispatch_withdraws_all_public_terminal_statuses_and_preserves_history(self):
        for index, status in enumerate(("solved", "disproved", "statement_bug")):
            with self.subTest(status=status):
                if index:
                    path = self.root / dispatch.LEDGER_REL
                    path.write_text(json.dumps({"schema": "referee-dispatch-v1", "reviewer_dispatches": []}),
                                    encoding="utf-8")
                self._set_terminal(status)
                previous = self.card()
                old_receipt = previous["audit_receipt"]
                old_grade = previous["originality_grade"]
                row = self.register(reviewer=f"reviewer-{status}", run=f"run-{status}")
                current = self.card()
                self.assertEqual((current["status"], current["validation_status"], current["review_status"]),
                                 ("pending_review", "Under-Review", "pending"))
                self.assertNotIn("originality_grade", current)
                self.assertEqual(current["audit_receipt"], old_receipt)
                self.assertEqual(current["referee_review_history"][-1]["originality_grade"], old_grade)
                self.assertEqual(current["referee_review_history"][-1]["status"], status)
                self.assertEqual(current["rounds"][-1]["details"]["dispatch_id"], row["dispatch_id"])

    def test_identical_retry_is_idempotent_and_does_not_add_round(self):
        first = self.register()
        round_after_first = self.card()["rounds"]
        retry = self.register()
        self.assertEqual(first, retry)
        self.assertEqual(len(self.ledger()["reviewer_dispatches"]), 1)
        self.assertEqual(self.card()["rounds"], round_after_first)

    def test_ledger_first_partial_failure_is_healed_by_same_retry(self):
        with patch.object(coordinator, "_commit", side_effect=OSError("simulated portfolio write failure")):
            with self.assertRaisesRegex(OSError, "simulated portfolio"):
                self.register()
        rows = self.ledger()["reviewer_dispatches"]
        self.assertEqual(len(rows), 1)
        dispatch_id = rows[0]["dispatch_id"]
        self.assertEqual(self.card()["status"], "solved")
        healed = self.register()
        self.assertEqual(healed["dispatch_id"], dispatch_id)
        self.assertEqual(len(self.ledger()["reviewer_dispatches"]), 1)
        self.assertEqual(self.card()["validation_status"], "Under-Review")

    def test_role_separation_and_only_one_unfinished_dispatch(self):
        with self.assertRaisesRegex(ValueError, "separate"):
            self.register(reviewer="solver")
        first = self.register()
        with self.assertRaisesRegex(ValueError, "already in progress"):
            self.register(reviewer="blue", run="run2")
        self.assertEqual(self.ledger()["reviewer_dispatches"][0]["dispatch_id"], first["dispatch_id"])

    def test_completed_review_digest_is_immutable_and_new_dispatch_is_latest(self):
        row = self.register()
        report = self.root / "attempts" / "demo" / "review.json"
        report.parent.mkdir(parents=True)
        opinion = {key: row[key] for key in ("attempt_id", "claim_id", "agent_run_id", "reviewer_id",
                                              "contributor_ids", "dispatch_id", "dispatched_utc")}
        opinion.update({"schema": "referee-review-v1", "signed_recommendation": {
            "reviewer_id": row["reviewer_id"], "recommendation": "veto",
            "rationale": "Found an issue.", "attestation": "Examined independently."}})
        report.write_text(json.dumps(opinion), encoding="utf-8")
        done = dispatch.finish(self.root, "demo", row["dispatch_id"])
        self.assertEqual(json.loads((self.root / done["archive"]).read_text(encoding="utf-8")), opinion)
        self.assertEqual(dispatch.finish(self.root, "demo", row["dispatch_id"]), done)
        opinion["signed_recommendation"]["recommendation"] = "approve"
        report.write_text(json.dumps(opinion), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "cannot be replaced"):
            dispatch.finish(self.root, "demo", row["dispatch_id"])
        newer = self.register(reviewer="blue", run="run2", when="2026-11-29T10:01:00Z")
        self.assertNotEqual(newer["dispatch_id"], row["dispatch_id"])
        self.assertEqual(self.ledger()["reviewer_dispatches"][-1]["status"], "dispatched")

    def test_optional_narrative_digest_uses_lf_normalization_but_keeps_trailing_spaces(self):
        narrative = self.root / "attempts" / "demo" / "REFEREE.md"
        narrative.parent.mkdir(parents=True, exist_ok=True)
        content = b"Reviewer notes  \r\nsecond line\r\n"
        narrative.write_bytes(content)
        digest = referee_gate.hashlib.sha256(b"Reviewer notes  \nsecond line\n").hexdigest()
        # The optional field has a separate invariant even when the review is not otherwise complete.
        review = self.root / "attempts" / "demo" / "review.json"
        review.write_text(json.dumps({"schema": "referee-review-v1", "narrative_sha256": digest}), encoding="utf-8")
        from unittest.mock import patch as mock_patch
        with mock_patch.object(referee_gate, "_ledger_entry", return_value={}):
            # Continue no further than the review's required claim validation.
            with self.assertRaisesRegex(referee_gate.RefereeGateError, "claim identity"):
                referee_gate.validate_review(self.root, "demo")
        narrative.write_bytes(b"Reviewer notes \nsecond line\n")
        with mock_patch.object(referee_gate, "_ledger_entry", return_value={}):
            with self.assertRaisesRegex(referee_gate.RefereeGateError, "REFEREE.md narrative changed"):
                referee_gate.validate_review(self.root, "demo")


if __name__ == "__main__":
    unittest.main(verbosity=2)
