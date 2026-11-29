import importlib.util
import json
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("coordinator", ROOT / "engine" / "coordinator.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)

class CoordinatorFlow(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory(prefix="coord-")
        self.d = Path(self.tmp.name)
        self.state = self.d / "state" / "PORTFOLIO.json"
        self.queue = self.d / "state" / "QUEUE.json"
        self.scout = self.d / "scout.py"
        self.scout.write_text('''def scan(path):\n    return [\n      {"id": "cand-t1", "tier": "T1", "score": 99, "name": "candidate 1", "revision": "rev"},\n      {"id": "cand-t2", "tier": "T2", "score": 98, "name": "candidate 2", "revision": "rev"},\n      {"id": "cand-t3", "tier": "T3", "score": 97, "name": "candidate 3", "revision": "rev"},\n      {"id": "cand-t4", "tier": "T4", "score": 96, "name": "candidate 4", "revision": "rev"},\n    ]\n''', encoding="utf-8")
        self.c = mod.Coordinator(self.state, self.queue)
        self.c.init(6, "rev", 37)

    def tearDown(self):
        self.tmp.cleanup()

    def rationale(self, s):
        return f"Substantive mathematical reason for investigating {s} now."

    def test_reserved_flagship_survives_rotation_while_easy_worker_progresses(self):
        self.c.register("FibonacciPrimes", "T4", "Flagship", "original.lean",
                        self.rationale("flagship"), "Derive a new congruence and prove it")
        self.c.bind("FibonacciPrimes", "innovation")
        self.c.reserve_flagship("innovation")
        before = self.c.show()["round"]
        with self.assertRaisesRegex(mod.CoordinatorError, "dedicated T4 worker"):
            self.c.result("FibonacciPrimes", "routine rotation", actual_status="paused")
        self.assertEqual(self.c.show()["round"], before)
        self.c.sync("scan-source", str(self.scout))
        self.c.claim("cand-t2", self.rationale("independent"), "Verify the second card", "sprint")
        self.c.result("cand-t2", "Checked a concrete boundary", actual_status="working")
        self.assertEqual(self.c.show()["attempts"]["FibonacciPrimes"]["owner"], "innovation")
        self.assertEqual(self.c.show()["attempts"]["cand-t2"]["owner"], "sprint")

    def test_snapshot_is_queue_only_then_claimed(self):
        result = self.c.sync("scan-source", str(self.scout))
        st = self.c.show()
        q = json.loads(self.queue.read_text(encoding="utf-8"))
        self.assertEqual(result["findings"], 4)
        self.assertEqual(st["attempts"], {})
        self.assertEqual(len(q["candidates"]), 4)
        self.assertEqual(q["hard_tiers"], ["T3", "T4"])
        self.assertEqual(q["hard_cap"], 2)
        self.c.claim("cand-t1", self.rationale("t1"), "Inspect source theorem and derive a counterexample")
        self.assertEqual(len(self.c.show()["attempts"]), 1)
        self.assertEqual(len(json.loads(self.queue.read_text())["candidates"]), 3)

    def test_sync_rejects_different_or_dirty_snapshot_without_round_change(self):
        before_round = self.c.show()["round"]
        with self.assertRaises(mod.CoordinatorError):
            self.c.sync("scan-source", str(self.scout), upstream_revision="other-rev")
        self.scout.write_text(self.scout.read_text(encoding="utf-8").replace('"revision": "rev"', '"revision": "rev+worktree:dirty"'), encoding="utf-8")
        with self.assertRaises(mod.CoordinatorError):
            self.c.sync("scan-source", str(self.scout))
        self.assertEqual(self.c.show()["round"], before_round)

    def test_t1_t2_unrestricted_hard_two_and_total_six(self):
        self.c.sync("scan-source", str(self.scout))
        for i, tier in enumerate(["T1", "T2", "T1", "T2", "T3", "T4", "T4"]):
            self.c.register(f"a{i}", tier, f"attempt {i}", f"source-{i}", self.rationale(str(i)), "Read the specific proof and record a concrete derivation")
        out = mod._rebalance_and_assign(self.c.show(), [f"w{i}" for i in range(6)], 8)
        self.assertEqual(len(out["assigned"]), 6)
        active = [x for x in self.c.show()["attempts"].values() if x.get("owner") and x.get("actual_status") in mod.ACTIVE_ACTUAL]
        self.assertEqual(len(active), 0)  # rebalance above operated on a detached snapshot
        self.c.sync("scan-source", str(self.scout), workers=[f"w{i}" for i in range(6)])
        active = [x for x in self.c.show()["attempts"].values() if x.get("owner") and x.get("actual_status") in mod.ACTIVE_ACTUAL]
        self.assertEqual(len(active), 6)
        self.assertEqual(sum(x["tier"] in {"T3", "T4"} for x in active), 2)

    def test_bind_legacy_preserves_owner_and_partial(self):
        legacy = self.d / "legacy.json"
        legacy.write_text(json.dumps({"attempts": [{"id": "fib-old-id", "declaration_id": "fib-decl", "active": True, "owner": "moonshot-parity", "status": "Partial", "name": "old Fibonacci", "rationale": "Historical Fibonacci investigation remains active with a known owner."}]}), encoding="utf-8")
        self.c.import_legacy(legacy, self.rationale("legacy import"))
        rec = self.c.show()["attempts"]["fib-decl"]
        self.assertEqual(rec["tier"], "T4")
        self.assertEqual(rec["owner"], "moonshot-parity")
        self.assertEqual(rec["actual_status"], "working")
        self.assertEqual(rec["validation_status"], "Partial")
        self.assertIn("fib-old-id", rec["source_ids"])
        with self.assertRaises(mod.CoordinatorError):
            self.c.register("fib-old-id", "T1", "dupe", "other", self.rationale("duplicate"), "Inspect a particular source line")

    def test_result_needs_evidence_and_remains_pending_audit(self):
        self.c.register("x", "T1", "x", "src", self.rationale("x"), "Check lemma statement and derive its implication")
        with self.assertRaises(mod.CoordinatorError):
            self.c.result("x", "I believe it is solved", outcome="solved")
        rec = self.c.result("x", "Derived candidate bound on the specified interval", outcome="solved", evidence="proof.txt")
        self.assertEqual(rec["status"], "pending_audit")
        self.assertEqual(rec["validation_status"], "Partial")
        self.assertEqual(rec["audit_status"], "pending")

    def test_hard_binding_refuses_third(self):
        for i in range(3):
            self.c.register(f"h{i}", "T3", f"hard {i}", f"src-{i}", self.rationale(f"hard {i}"), "Inspect the proof obligation at the stated location")
        self.c.bind("h0", "worker0")
        self.c.bind("h1", "worker1")
        with self.assertRaises(mod.CoordinatorError):
            self.c.bind("h2", "worker2")

    def test_uniform_draw_registers_and_binds_atomically_then_exhausts(self):
        self.c.sync("scan-source", str(self.scout))
        first = self.c.draw("draw-worker")
        self.assertIn(first["tier"], {"T1", "T2"})
        self.assertEqual(first["owner"], "draw-worker")
        self.assertEqual(first["actual_status"], "assigned")
        self.assertEqual(first["draw"]["pool_size"], 2)
        replay = self.c.draw("draw-worker")
        self.assertEqual(replay["id"], first["id"])
        self.assertEqual(replay["rounds"], first["rounds"])
        self.c.result(first["id"], "Recorded a concrete route and returned the worker to the pool", actual_status="paused")
        second = self.c.draw("draw-worker")
        self.assertNotEqual(first["id"], second["id"])
        self.assertEqual(second["draw"]["pool_size"], 1)
        self.assertEqual(second["next_action"], "Inspect the selected declaration and record a concrete proof route")

    def test_three_candidate_draw_records_preference_and_leaves_losers_eligible(self):
        findings = [
            {"id": "prime-a", "tier": "T1", "score": 91, "name": "PrimeAlpha",
             "statement": "A prime divides the specified integer.", "path": "NumberTheory/A.lean",
             "revision": "rev"},
            {"id": "graph-b", "tier": "T1", "score": 90, "name": "GraphBeta",
             "statement": "Every graph has the stated property.", "path": "Graphs/B.lean",
             "revision": "rev"},
            {"id": "comb-c", "tier": "T2", "score": 80, "name": "CombinatoricsGamma",
             "statement": "The finite set has the stated partition.", "path": "Combinatorics/C.lean",
             "revision": "rev"},
            {"id": "other-d", "tier": "T1", "score": 75, "name": "OtherDelta",
             "statement": "A specific assertion holds.", "path": "Other/D.lean",
             "revision": "rev"},
        ]
        self.scout.write_text(f"def scan(path):\n    return {findings!r}\n", encoding="utf-8")
        self.c.sync("scan-source", str(self.scout))
        before_draw = self.c.show()
        eligible_before_draw = [
            candidate for candidate in before_draw["scout_snapshot"]
            if candidate["tier"] in {"T1", "T2"}
        ]

        first = self.c.draw("draw-worker")
        draw = first["draw"]
        self.assertEqual(draw["draw_protocol"], "gacha-draw-v1.1-three-candidates")
        self.assertEqual(draw["preference_rule_version"], mod.DRAW_RULES.PREFERENCE_RULE_VERSION)
        self.assertEqual(draw["pool_size"], 4)
        self.assertEqual(draw["preferred_pool_size"], 3)
        self.assertEqual(len(draw["candidates"]), 3)
        self.assertEqual(draw["selected_id"], draw["candidates"][draw["selected_index"]]["id"])
        self.assertIn("statement:prime", draw["candidates"][0]["preference"]["reason"]
                      + " ".join(c["preference"]["reason"] for c in draw["candidates"]))
        self.assertEqual(len(draw["eligible_pool_sha256"]), 64)
        self.assertEqual(len(draw["candidate_shortlist_sha256"]), 64)
        self.assertIn("\x00", draw["seed_material"])
        replayed = mod.DRAW_RULES.build_draw_receipt(
            eligible_before_draw,
            draw["seed_material"],
            draw["round"],
            draw["snapshot_round"],
        )
        self.assertEqual(replayed, draw)

        # Only the selected candidate is represented by an attempt; both losing entries stay queued.
        self.assertEqual(set(self.c.show()["attempts"]), {first["id"]})
        first_ids = {candidate["id"] for candidate in draw["candidates"]}
        loser_ids = first_ids - {first["id"]}
        queue_ids = {candidate["id"] for candidate in json.loads(self.queue.read_text(encoding="utf-8"))["candidates"]}
        self.assertTrue(loser_ids <= queue_ids)

        self.c.result(first["id"], "Released the selected seat after the draw receipt was recorded", actual_status="paused")
        second = self.c.draw("draw-worker")
        second_ids = {candidate["id"] for candidate in second["draw"]["candidates"]}
        self.assertTrue(loser_ids <= second_ids)

    def test_draw_respects_total_seat_cap_without_advancing_state(self):
        state = self.d / "single-seat" / "PORTFOLIO.json"
        queue = self.d / "single-seat" / "QUEUE.json"
        c = mod.Coordinator(state, queue)
        c.init(1, "rev", 37)
        c.sync("scan-source", str(self.scout))
        c.register("occupier", "T1", "occupying work", "source-occupier",
                   self.rationale("occupying work"), "Inspect the exact source and write a concrete next step")
        c.bind("occupier", "worker-one")
        before = c.show()
        with self.assertRaises(mod.CoordinatorError):
            c.draw("worker-two")
        after = c.show()
        self.assertEqual(after["round"], before["round"])
        self.assertEqual(after["attempts"], before["attempts"])

    def test_manual_registration_dedupes_scanner_aliases(self):
        self.c.sync("scan-source", str(self.scout))
        record = self.c.register("manual-candidate-1", "T1", "candidate 1", "scan-source",
                                 self.rationale("manual candidate alias"),
                                 "Compare the declaration text with the proposed proof route")
        self.assertIn("cand-t1", record["source_ids"])
        queue = json.loads(self.queue.read_text(encoding="utf-8"))
        self.assertEqual({x["id"] for x in queue["candidates"]}, {"cand-t2", "cand-t3", "cand-t4"})

    def test_rebuild_migrates_old_alias_without_touching_round_receipts(self):
        self.c.sync("scan-source", str(self.scout))
        self.c.register("older-id", "T1", "candidate 1", "scan-source",
                        self.rationale("older attempt"), "Compare the exact source and current route")
        with mod.state_lock(self.state):
            state = mod.load_state(self.state)
            state["attempts"]["older-id"]["source_ids"] = ["older-id"]
            mod.atomic_json(self.state, state)
        before_rounds = self.c.show()["attempts"]["older-id"]["rounds"]
        queue = self.c.rebuild_queue()
        after = self.c.show()["attempts"]["older-id"]
        self.assertIn("cand-t1", after["source_ids"])
        self.assertEqual(before_rounds, after["rounds"])
        self.assertNotIn("cand-t1", {x["id"] for x in queue["candidates"]})

    def test_result_rejects_stale_worker_snapshot_without_mutation(self):
        self.c.register("optimistic", "T1", "optimistic theorem", "FormalConjectures/X.lean",
                        self.rationale("optimistic"), "Inspect the exact source theorem and derive its negation")
        self.c.bind("optimistic", "worker-a")
        original = self.c.show()["attempts"]["optimistic"]
        stale_rounds = list(original["rounds"])
        self.c.result("optimistic", "Worker records an interim observation", expected_owner="worker-a",
                      expected_rounds=stale_rounds)
        before = self.c.show()["attempts"]["optimistic"]
        with self.assertRaises(mod.CoordinatorError):
            self.c.result("optimistic", "Stale worker tries to overwrite the card", expected_owner="worker-a",
                          expected_rounds=stale_rounds)
        after = self.c.show()["attempts"]["optimistic"]
        self.assertEqual(after, before)

    def _audit_receipt(self, manifest):
        probe_hash = mod.hashlib.sha256(b"reconstructed probe").hexdigest()
        digest = mod._audit_inputs_digest(manifest.parent, manifest, probe_hash)
        return {
            "receipt_version": 1,
            "status": "audit_passed",
            "claim_id": "oeis-claim",
            "classification": "disproved",
            "upstream_revision": "rev",
            "source_name": "FormalConjectures.OEIS.A189409",
            "source_path": "FormalConjectures/OEIS/A189409.lean",
            "source_anchor_sha256": "a" * 64,
            "source_dependency_sha256": {},
            "target_file": "attempts/OEIS/A189409/Counterexample.lean",
            "target_name": "Gacha.OEIS.A189409.counterexample",
            "target_module": "Gacha.OEIS.A189409.Counterexample",
            "relation": "negation",
            "manifest_path": manifest.name,
            "manifest_sha256": mod.hashlib.sha256(manifest.read_bytes()).hexdigest(),
            "audited_tree": digest,
            "audit_inputs_sha256": digest,
            "generated_probe_sha256": probe_hash,
            "kernel_replays": [],
            "lake_build_exit": 0,
            "axiom_audit": {"status": "passed", "report_count": 1,
                            "reported_names": ["Gacha.OEIS.A189409.counterexample"]},
        }

    def test_accept_audit_reruns_and_transitions_pending_to_disproved(self):
        root = self.d / "project"
        root.mkdir()
        manifest = root / "claims.json"
        manifest.write_text("{}", encoding="utf-8")
        receipt_path = self.d / "receipt.json"
        receipt = self._audit_receipt(manifest)
        receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
        self.c.register("oeis-claim", "T1", "FormalConjectures.OEIS.A189409",
                        "FormalConjectures/OEIS/A189409.lean", self.rationale("OEIS counterclaim"),
                        "Prove the exact negation in the candidate theorem module")
        self.c.result("oeis-claim", "Submitted the exact negation theorem for full audit",
                      outcome="disproved", evidence=str(receipt_path))
        before = self.c.show()["attempts"]["oeis-claim"]
        self.assertEqual(before["status"], "pending_audit")
        def concurrent_unrelated_update(*args):
            self.c.register("parallel-item", "T2", "unrelated theorem", "FormalConjectures/Y.lean",
                            self.rationale("parallel item"), "Inspect its independent source declaration")
            return receipt

        with patch.object(mod, "_run_live_audit_receipt", side_effect=concurrent_unrelated_update) as live:
            accepted = self.c.accept_audit("oeis-claim", receipt_path, root, self.d, manifest)
        live.assert_called_once()
        self.assertEqual(accepted["status"], "pending_review")
        self.assertEqual(accepted["kernel_outcome"], "disproved")
        self.assertEqual(accepted["validation_status"], "Under-Review")
        self.assertEqual(accepted["audit_status"], "accepted")
        self.assertEqual(accepted["audit_receipt"]["audited_tree"], receipt["audited_tree"])
        self.assertIn("parallel-item", self.c.show()["attempts"])

    def test_accept_audit_rejects_wrong_source_or_forged_tree(self):
        root = self.d / "project"
        root.mkdir()
        manifest = root / "claims.json"
        manifest.write_text("{}", encoding="utf-8")
        receipt_path = self.d / "receipt.json"
        receipt = self._audit_receipt(manifest)
        self.c.register("oeis-claim", "T1", "FormalConjectures.OEIS.A189409",
                        "FormalConjectures/OEIS/A189409.lean", self.rationale("OEIS counterclaim"),
                        "Prove the exact negation in the candidate theorem module")
        self.c.result("oeis-claim", "Submitted the exact negation theorem for full audit",
                      outcome="disproved", evidence=str(receipt_path))
        receipt["source_name"] = "Different.Original.Theorem"
        receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
        with self.assertRaises(mod.CoordinatorError):
            self.c.accept_audit("oeis-claim", receipt_path, root, self.d, manifest)
        receipt["source_name"] = "FormalConjectures.OEIS.A189409"
        receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
        fresh = dict(receipt, audited_tree="sha256:" + "e" * 64)
        with patch.object(mod, "_run_live_audit_receipt", return_value=fresh):
            with self.assertRaises(mod.CoordinatorError):
                self.c.accept_audit("oeis-claim", receipt_path, root, self.d, manifest)
        self.assertEqual(self.c.show()["attempts"]["oeis-claim"]["status"], "pending_audit")

    def test_vcdim_real_manifest_replay_certifies_generated_text_hash_difference(self):
        full_manifest = json.loads((ROOT / "engine" / "claims.json").read_text(encoding="utf-8"))
        claim = next(item for item in full_manifest["claims"]
                     if item["id"] == "VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3")
        replay = claim["replay"]
        self.assertIn("@[to_additive", replay["text"])
        self.assertIn("HasMulVCNDimAtMost", replay["text"])
        self.assertEqual(replay["kind"], "to_additive_rfl_v1")
        self.assertEqual(replay["target_name"], "VCDimConvex.HasAddVCNDimAtMost")

        root = self.d / "project"
        manifest = root / "engine" / "claims.json"
        manifest.parent.mkdir(parents=True)
        manifest.write_text(json.dumps(full_manifest, ensure_ascii=False), encoding="utf-8")
        receipt_path = self.d / "vcdim-receipt.json"
        namespace = f"AuditReplay{full_manifest['claims'].index(claim)}"
        generated_check = (
            f"example {{G : Type*}} [AddCommGroup G] (A : Set G) (n d : ℕ) :\n"
            f"    {namespace}.HasAddVCNDimAtMost A n d = {replay['target_name']} A n d := rfl"
        )
        probe = "VCDim generated audit probe fixture"
        generated_probe_hash = mod.hashlib.sha256(probe.encode()).hexdigest()
        replay_module = "\n".join([f"namespace {namespace}", replay["context"], replay["text"],
                                    f"end {namespace}", generated_check, ""])
        replay_entry = {
            "status": "passed",
            "tag": "to_additive_rfl_v1",
            "source_path": replay["path"],
            "import": replay["import"],
            "source_sha256": mod.hashlib.sha256(replay["text"].encode()).hexdigest(),
            "context_sha256": mod.hashlib.sha256(replay["context"].encode()).hexdigest(),
            "check_sha256": mod.hashlib.sha256(generated_check.encode()).hexdigest(),
            "generated_module_sha256": mod.hashlib.sha256(replay_module.encode()).hexdigest(),
            "generated_probe_sha256": generated_probe_hash,
            "source_name": "HasMulVCNDimAtMost",
            "generated_name": f"{namespace}.HasAddVCNDimAtMost",
            "target_name": replay["target_name"],
            "target_module": claim["target"]["module"],
            "support": [
                {"source_path": fragment["path"],
                 "source_sha256": mod.hashlib.sha256(fragment["text"].encode()).hexdigest()}
                for fragment in replay["support"]
            ],
        }
        canonical = json.dumps({k: v for k, v in replay_entry.items() if k != "status"},
                               ensure_ascii=False, sort_keys=True, separators=(",", ":"))
        replay_hash = mod.hashlib.sha256(canonical.encode()).hexdigest()
        replay_entry["replay_hash"] = replay_hash
        upstream_hash = replay_entry["source_sha256"]
        generated_hash = mod.hashlib.sha256(b"generated additive declaration text").hexdigest()
        self.assertNotEqual(upstream_hash, generated_hash)
        digest = mod._audit_inputs_digest(root, manifest, generated_probe_hash)
        receipt = {
            "receipt_version": 1,
            "status": "audit_passed",
            "claim_id": claim["id"],
            "classification": "solved",
            "upstream_revision": full_manifest["upstream_revision"],
            "source_name": claim["source"]["name"],
            "source_path": claim["source"]["path"],
            "source_anchor_sha256": "2" * 64,
            "source_dependency_sha256": {
                "VCDimConvex.HasMulVCNDimAtMost": {
                    "upstream": upstream_hash,
                    "local": generated_hash,
                    "path": replay["path"],
                    "target_file": claim["target"]["file"],
                    "target_name": replay["target_name"],
                    "verification": "kernel_replay",
                    "replay_hash": replay_hash,
                }
            },
            "target_file": claim["target"]["file"],
            "target_name": claim["target"]["name"],
            "target_module": claim["target"]["module"],
            "relation": "same",
            "manifest_path": "engine/claims.json",
            "manifest_sha256": mod.hashlib.sha256(manifest.read_bytes()).hexdigest(),
            "audited_tree": digest,
            "audit_inputs_sha256": digest,
            "generated_probe_sha256": generated_probe_hash,
            "kernel_replays": [replay_entry],
            "lake_build_exit": 0,
            "axiom_audit": {"status": "passed", "report_count": 1,
                            "reported_names": [claim["target"]["name"]]},
        }
        receipt_path.write_text(json.dumps(receipt, ensure_ascii=False), encoding="utf-8")
        checked = mod._read_receipt(receipt_path)
        self.assertEqual(checked["kernel_replays"][0]["replay_hash"], replay_hash)

        receipt["source_dependency_sha256"]["VCDimConvex.HasMulVCNDimAtMost"]["verification"] = "source_only"
        receipt_path.write_text(json.dumps(receipt, ensure_ascii=False), encoding="utf-8")
        with self.assertRaises(mod.CoordinatorError):
            mod._read_receipt(receipt_path)

if __name__ == "__main__":
    unittest.main(verbosity=2)
