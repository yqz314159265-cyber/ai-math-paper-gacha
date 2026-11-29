import hashlib
import json
import sys
import tempfile
import types
import unittest
from pathlib import Path
from unittest.mock import patch

ENGINE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ENGINE))
import coordinator
import referee_gate


class RefereeGateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.attempt = "claim-1"
        self.attempt_dir = self.root / "attempts" / self.attempt
        self.attempt_dir.mkdir(parents=True)
        self.target = self.attempt_dir / "Candidate.lean"
        self.target.write_bytes(b"theorem candidate : True := True.intro\n")
        self.evidence = self.attempt_dir / "REPORT.md"
        self.evidence.write_text("Independent proof report.\n", encoding="utf-8")
        self.manifest = self.root / "engine" / "claims.json"
        self.manifest.parent.mkdir()
        self.manifest.write_text("{}\n", encoding="utf-8")
        self.receipt_dir = self.root / "state" / "referee-kernel"
        self.receipt_dir.mkdir(parents=True)
        self.ledger_path = self.root / "state" / "referee-dispatch" / "run-ledger.json"
        self.ledger_path.parent.mkdir(parents=True)
        self.receipt = self.make_receipt()
        self.receipt_sha = referee_gate.canonical_sha256(self.receipt)
        self.archive = self.receipt_dir / f"{self.attempt}.json"
        self.claim = {"id": "claim-1", "source_name": "Source.claim", "source_path": "Formal/C.lean",
                      "statement": "theorem claim : True", "pinned_revision": "a" * 40,
                      "source_sha256": "b" * 64}
        self.material = {
            "candidate_lean": [{"path": "attempts/claim-1/Candidate.lean", "sha256": self.hash(self.target)}],
            "evidence": [{"path": "attempts/claim-1/REPORT.md", "sha256": self.hash(self.evidence)}],
            "build_inputs": [{"path": "engine/claims.json#claim-1", "sha256": "c" * 64},
                             {"path": "lakefile.toml", "sha256": "d" * 64}],
            "identity_sha256": "e" * 64,
        }
        self.archive.write_text(json.dumps({"receipt_sha256": self.receipt_sha,
                                            "material_identity_sha256": self.material["identity_sha256"]}),
                                encoding="utf-8")
        self.review = self.make_review()
        self.review_path = self.attempt_dir / "review.json"
        self.review_path.write_text(json.dumps(self.review), encoding="utf-8")
        decisions = self.root / "state" / "referee-dispatch" / "decisions"
        decisions.mkdir()
        review_digest = referee_gate.canonical_sha256(self.review)
        (decisions / f"{review_digest}.json").write_text(json.dumps(self.review, indent=2), encoding="utf-8")
        self.ledger_path.write_text(json.dumps({"schema": "referee-dispatch-v1", "reviewer_dispatches": [
            {"attempt_id": self.attempt, "claim_id": self.claim["id"], "dispatch_id": "d-1",
             "agent_run_id": "run-1", "reviewer_id": "independent-reviewer",
             "contributor_ids": ["proof-worker"], "dispatched_utc": "2026-11-29T12:00:00Z",
             "completed_utc": "2026-11-29T12:10:00Z",
             "status": "completed", "independence": "Fresh context and no authorship.",
             "archive": f"state/referee-dispatch/decisions/{review_digest}.json",
             "review_sha256": referee_gate.canonical_sha256(self.review)}]}), encoding="utf-8")
        self.install_helper_mocks()

    def tearDown(self):
        for name in ("referee_material", "referee_kernel"):
            sys.modules.pop(name, None)
        self.tmp.cleanup()

    @staticmethod
    def hash(path):
        return hashlib.sha256(path.read_bytes()).hexdigest()

    def make_receipt(self):
        return {"receipt_version": 2, "status": "audit_passed", "claim_id": "claim-1",
                "classification": "solved", "upstream_revision": "a" * 40,
                "source_name": "Source.claim", "source_path": "Formal/C.lean",
                "target_file": "attempts/claim-1/Candidate.lean", "target_name": "candidate",
                "target_module": "Candidate", "relation": "same", "manifest_path": "engine/claims.json",
                "manifest_sha256": "f" * 64, "audited_tree": "sha256:" + "1" * 64,
                "audit_inputs_sha256": "sha256:" + "1" * 64, "lake_build_exit": 0,
                "axiom_audit": {"status": "passed"}, "kernel_replays": [], "declaration_inventory": {}}

    def make_review(self):
        return {"schema": "referee-review-v1", "attempt_id": self.attempt, "claim_id": self.claim["id"],
                "dispatch_id": "d-1", "agent_run_id": "run-1", "reviewer_id": "independent-reviewer",
                "contributor_ids": ["proof-worker"], "dispatched_utc": "2026-11-29T12:00:00Z",
                "completed_utc": "2026-11-29T12:10:00Z",
                "claim": self.claim, "material": self.material, "receipt_sha256": self.receipt_sha,
                "pinned_source": {"commit": self.claim["pinned_revision"],
                                  "source_sha256": self.claim["source_sha256"]},
                "grade": "Novel-Candidate",
                "primary_math_statement": {"text": "For every n...", "source_name": "Source.claim",
                                            "source_path": "Formal/C.lean"},
                "side_condition_tests": [{"condition": "n is positive", "result": "checked", "evidence": "boundary table"}],
                "prior_art_searches": {key: {"status": "searched", "query": "claim", "results": []}
                                        for key in referee_gate.SEARCHES},
                "checks": {key: {"status": "pass", "reason": "Evidence checked."} for key in referee_gate.CHECKS},
                "signed_recommendation": {"reviewer_id": "independent-reviewer", "recommendation": "approve",
                                          "rationale": "All required checks passed.", "attestation": "reviewer attests"}}

    def install_helper_mocks(self):
        material_module = types.ModuleType("referee_material")

        def verify_material(root, attempt_id, review):
            if self.hash(self.target) != review["material"]["candidate_lean"][0]["sha256"]:
                raise ValueError("candidate material changed")
            return {"claim": review["claim"], "material": review["material"]}

        material_module.verify_material = verify_material
        kernel_module = types.ModuleType("referee_kernel")
        kernel_module.load_receipt = lambda root, attempt_id: self.receipt
        sys.modules["referee_material"] = material_module
        sys.modules["referee_kernel"] = kernel_module

    def save_review(self, update_ledger=True):
        self.review_path.write_text(json.dumps(self.review), encoding="utf-8")
        if update_ledger:
            ledger = json.loads(self.ledger_path.read_text(encoding="utf-8"))
            digest = referee_gate.canonical_sha256(self.review)
            decisions = self.root / "state" / "referee-dispatch" / "decisions"
            archive = decisions / f"{digest}.json"
            if not archive.exists():
                archive.write_text(json.dumps(self.review, indent=2), encoding="utf-8")
            ledger["reviewer_dispatches"][0]["review_sha256"] = digest
            ledger["reviewer_dispatches"][0]["archive"] = f"state/referee-dispatch/decisions/{digest}.json"
            self.ledger_path.write_text(json.dumps(ledger), encoding="utf-8")

    def test_approved_review_is_bound_to_real_dispatch_receipt_and_material(self):
        result = referee_gate.validate_review(self.root, self.attempt)
        self.assertEqual(result["decision"], "approved")
        self.assertEqual(result["outcome"], "solved")

    def test_tampered_candidate_rejected(self):
        self.target.write_bytes(b"changed\n")
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "material verification"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_same_reviewer_and_contributor_rejected(self):
        self.review["contributor_ids"] = ["independent-reviewer"]
        self.save_review()
        ledger = json.loads(self.ledger_path.read_text())
        ledger["reviewer_dispatches"][0]["contributor_ids"] = ["independent-reviewer"]
        self.ledger_path.write_text(json.dumps(ledger), encoding="utf-8")
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "disjoint"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_missing_or_mismatched_check_rejected(self):
        del self.review["checks"]["prior_art"]
        self.save_review()
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "four required"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_post_attestation_review_edit_is_rejected(self):
        self.review["grade"] = "Known-Formalized"
        self.save_review(update_ledger=False)
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "not bound to these exact"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_newer_dispatch_invalidates_old_review_replay(self):
        ledger = json.loads(self.ledger_path.read_text(encoding="utf-8"))
        newer = dict(ledger["reviewer_dispatches"][0], dispatch_id="d-2", agent_run_id="run-2",
                     status="dispatched", review_sha256=None, completed_utc=None)
        ledger["reviewer_dispatches"].append(newer)
        self.ledger_path.write_text(json.dumps(ledger), encoding="utf-8")
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "newer reviewer dispatch"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_pending_and_blocked_do_not_close(self):
        self.review["checks"]["anti_vacuity"] = {"status": "pending", "reason": "Need another edge case."}
        self.save_review()
        self.assertEqual(referee_gate.validate_review(self.root, self.attempt)["decision"], "Under-Review")
        self.review["checks"]["anti_vacuity"] = {"status": "blocked", "reason": "Source unavailable."}
        self.save_review()
        self.assertEqual(referee_gate.validate_review(self.root, self.attempt)["decision"], "Blocked")

    def test_statement_bug_is_only_a_vetted_source_mismatch(self):
        self.review["grade"] = "Statement-Bug"
        self.review["checks"]["formalization_fidelity"] = {"status": "fail", "reason": "Missing hypothesis."}
        self.review["statement_bug"] = {"source_mismatch": "Formalization omits positivity.", "evidence": ["source text"]}
        self.review["signed_recommendation"]["recommendation"] = "Statement-Bug"
        self.save_review()
        self.assertEqual(referee_gate.validate_review(self.root, self.attempt)["decision"], "Statement-Bug")
        self.review["statement_bug"]["evidence"] = []
        self.save_review()
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "substantiated"):
            referee_gate.validate_review(self.root, self.attempt)

    def test_sweep_rejects_manual_public_closure_and_accepts_reviewed_closure(self):
        record = {"status": "solved", "validation_status": "Solved", "kernel_outcome": "solved",
                  "audit_receipt": {key: self.receipt[key] for key in (
                      "claim_id", "source_name", "source_path", "target_file", "target_name", "target_module",
                      "upstream_revision", "relation", "classification")},
                  "referee_kernel_receipt": {"path": f"state/referee-kernel/{self.attempt}.json",
                                             "receipt_sha256": self.receipt_sha,
                                             "material_identity_sha256": self.material["identity_sha256"]},
                  "referee_review": {"decision": "approved", "review_sha256": referee_gate.canonical_sha256(self.review),
                                     "receipt_sha256": self.receipt_sha, "reviewer_id": self.review["reviewer_id"],
                                     "dispatch_id": self.review["dispatch_id"], "grade": self.review["grade"],
                                     "outcome": "solved"}}
        state = {"attempts": {self.attempt: record}}
        closure = referee_gate.verify_public_closures(self.root, state)[0]
        self.assertEqual(closure["decision"], "approved")
        self.assertNotIn("receipt", closure)
        self.review["signed_recommendation"]["recommendation"] = "veto"
        self.save_review()
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "lacks an approved"):
            referee_gate.verify_public_closures(self.root, state)

    def test_publication_report_header_and_adversarial_grade_match_state(self):
        report = (self.attempt_dir / "REPORT.md")
        report.write_text("# Claim\n\n> **100% AI autonomous project (AI-Generated Math Gacha)**\n> Status: 本仓验证状态 **Solved**\n\n## Adversarial Review\nGrade: Novel-Candidate\n", encoding="utf-8")
        state = {"attempts": {self.attempt: {"status": "solved", "originality_grade": "Novel-Candidate"}}}
        self.assertEqual(referee_gate.verify_publication_reports(self.root, state), [self.attempt])
        report.write_text(report.read_text(encoding="utf-8").replace("Grade: Novel-Candidate", "Grade: Known-Formalized"), encoding="utf-8")
        with self.assertRaisesRegex(referee_gate.RefereeGateError, "grade differs"):
            referee_gate.verify_publication_reports(self.root, state)

    def test_statement_bug_is_in_terminal_closure_sweep(self):
        self.review["grade"] = "Statement-Bug"
        self.review["checks"]["formalization_fidelity"] = {"status": "fail", "reason": "Source hypothesis omitted."}
        self.review["statement_bug"] = {"source_mismatch": "A source condition was omitted.",
                                         "evidence": ["pinned source comparison"]}
        self.review["signed_recommendation"]["recommendation"] = "Statement-Bug"
        self.save_review()
        digest = referee_gate.canonical_sha256(self.review)
        record = {"status": "statement_bug", "validation_status": "Statement-Bug", "kernel_outcome": "solved",
                  "audit_receipt": {key: self.receipt[key] for key in (
                      "claim_id", "source_name", "source_path", "target_file", "target_name", "target_module",
                      "upstream_revision", "relation", "classification")},
                  "referee_kernel_receipt": {"path": f"state/referee-kernel/{self.attempt}.json",
                                             "receipt_sha256": self.receipt_sha,
                                             "material_identity_sha256": self.material["identity_sha256"]},
                  "referee_review": {"decision": "Statement-Bug", "review_sha256": digest,
                                     "receipt_sha256": self.receipt_sha, "reviewer_id": self.review["reviewer_id"]}}
        state = {"attempts": {self.attempt: record}}
        self.assertEqual(referee_gate.verify_public_closures(self.root, state)[0]["decision"], "Statement-Bug")


class CoordinatorApplyReviewTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.state = self.root / "state" / "PORTFOLIO.json"
        self.coord = coordinator.Coordinator(self.state)
        self.coord.init(3, "pinned-rev", 7)
        self.coord.register("a1", "T1", "Claim", "Formal/C.lean",
                            "This claim has a substantive proof question that warrants research.",
                            "Prove the exact source declaration with a checked candidate proof")
        self.coord.result("a1", "Submitted a proof artifact for kernel audit", outcome="solved", evidence="proof.lean")
        with coordinator.state_lock(self.state):
            state = coordinator.load_state(self.state)
            record = state["attempts"]["a1"]
            record.update({"status": "pending_review", "validation_status": "Under-Review",
                           "review_status": "pending", "kernel_outcome": "solved", "audit_status": "accepted",
                           "audit_receipt": {"claim_id": "a1"}})
            coordinator._commit(self.state, self.state.with_name("QUEUE.json"), state)

    def tearDown(self):
        self.tmp.cleanup()

    def test_only_independent_gate_verdict_can_close_and_new_review_can_resolve_bug(self):
        verdict = {"decision": "approved", "grade": "Known-Formalized", "outcome": "solved",
                   "review_sha256": "a" * 64, "receipt_sha256": "b" * 64,
                   "reviewer_id": "reviewer-2", "dispatch_id": "dispatch-2",
                   "receipt": {"receipt_version": 2}, "material_identity_sha256": "c" * 64}
        with patch.object(referee_gate, "validate_review", return_value=verdict):
            accepted = self.coord.apply_review("a1", self.root)
        self.assertEqual((accepted["status"], accepted["validation_status"]), ("solved", "Solved"))
        self.assertEqual(accepted["originality_grade"], "Known-Formalized")
        with patch.object(referee_gate, "validate_review", return_value=verdict):
            with self.assertRaisesRegex(coordinator.CoordinatorError, "already applied"):
                self.coord.apply_review("a1", self.root)
        newer = dict(verdict, review_sha256="e" * 64, receipt_sha256="f" * 64,
                     reviewer_id="reviewer-3", dispatch_id="dispatch-4")
        with patch.object(referee_gate, "validate_review", return_value=newer):
            reviewed_again = self.coord.apply_review("a1", self.root)
        self.assertEqual((reviewed_again["status"], reviewed_again["referee_review"]["reviewer_id"]),
                         ("solved", "reviewer-3"))

    def test_statement_bug_and_blocked_stay_unclosed(self):
        bug = {"decision": "Statement-Bug", "grade": "Statement-Bug", "outcome": "solved",
               "review_sha256": "c" * 64, "receipt_sha256": "b" * 64,
               "reviewer_id": "reviewer-2", "dispatch_id": "dispatch-3",
               "receipt": {"receipt_version": 2}, "material_identity_sha256": "c" * 64}
        with patch.object(referee_gate, "validate_review", return_value=bug):
            result = self.coord.apply_review("a1", self.root)
        self.assertEqual((result["status"], result["validation_status"]), ("statement_bug", "Statement-Bug"))
        blocked = dict(bug, decision="Blocked", grade="Novel-Candidate", review_sha256="d" * 64)
        with patch.object(referee_gate, "validate_review", return_value=blocked):
            result = self.coord.apply_review("a1", self.root)
        self.assertEqual((result["status"], result["validation_status"]), ("pending_review", "Blocked"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
