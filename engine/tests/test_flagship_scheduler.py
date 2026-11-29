import json
import re
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from engine import flagship_scheduler as fs


HEAD = "0123456789abcdef0123456789abcdef01234567"


class FlagshipRounds(unittest.TestCase):
    def setUp(self):
        test_tmp = Path(__file__).resolve().parents[1] / "test-tmp"
        test_tmp.mkdir(exist_ok=True)
        self.tmp = tempfile.TemporaryDirectory(prefix="flagship-round-", dir=test_tmp)
        self.root = Path(self.tmp.name)
        self.source_root = self.root / "attempts" / "FibonacciPrimes"
        (self.source_root / "Gacha").mkdir(parents=True)
        (self.source_root / "Gacha.lean").write_text(
            "import Gacha.Base\n", encoding="utf-8")
        (self.source_root / "Gacha" / "Base.lean").write_text(
            "namespace MathGacha\ntheorem old_result : True := by trivial\nend MathGacha\n",
            encoding="utf-8")
        self.portfolio_path = self.root / "PORTFOLIO.json"
        self.ledger = fs.Ledger(self.root / "state" / "RESEARCH_ROUNDS.json")
        self.portfolio = {
            "round": 72,
            "parallelism": 6,
            "flagship_seat": {"id": "FibonacciPrimes", "owner": "moonshot-parity",
                              "rounds": "state/RESEARCH_ROUNDS.json"},
            "attempts": {
                "FibonacciPrimes": {"id": "FibonacciPrimes", "tier": "T4", "status": "open",
                                     "actual_status": "working", "owner": "moonshot-parity"},
                "t1-card": {"id": "t1-card", "tier": "T1", "status": "open",
                            "actual_status": "working", "owner": "worker-t1"},
                "t2-card": {"id": "t2-card", "tier": "T2", "status": "open",
                            "actual_status": "working", "owner": "worker-t2"},
                "other-hard": {"id": "other-hard", "tier": "T3", "status": "open",
                               "actual_status": "working", "owner": "worker-t3"},
            },
        }
        self.portfolio_path.write_text(json.dumps(self.portfolio), encoding="utf-8")
        self.baseline_path = self.root / "round-start.json"
        with patch.object(fs, "_git_head", return_value=HEAD):
            fs.capture_baseline(self.root, self.portfolio_path,
                                "Find a signed multiplier route yielding a finite-field certificate.",
                                self.baseline_path, declaration_reader=self.declarations)

    def declarations(self, root):
        rows = []
        for path in fs.project_files(root):
            clean = fs.strip_lean_comments(path.read_text(encoding="utf-8"))
            namespace = ""
            for line_no, line in enumerate(clean.splitlines(), 1):
                ns = re.match(r"^\s*namespace\s+(\S+)", line)
                if ns:
                    namespace = ns.group(1)
                declaration = fs.THEOREM_RE.match(line)
                if declaration:
                    rows.append({"name": f"{namespace}.{declaration.group(1)}" if namespace else declaration.group(1),
                                 "file": path.relative_to(root).as_posix(), "line": line_no,
                                 "kind": "theorem", "private": False})
        return rows

    def tearDown(self):
        self.tmp.cleanup()

    def open(self):
        with patch.object(fs, "_git_head", return_value=HEAD):
            return fs.open_round(self.ledger, self.root, self.portfolio_path,
                                 self.baseline_path, "moonshot-parity",
                                 declaration_reader=self.declarations)

    def test_source_digest_survives_git_line_ending_conversion(self):
        path = self.root / "LineEndings.lean"
        path.write_bytes(b"theorem fresh : True := trivial\r\n")
        windows = fs.sha256_file(path)
        path.write_bytes(b"theorem fresh : True := trivial\n")
        self.assertEqual(windows, fs.sha256_file(path))

    def test_round_is_separate_from_legacy_counter_and_pins_one_hard_seat(self):
        # Bookkeeping events may advance after a prospective source snapshot.
        self.portfolio["round"] = 74
        self.portfolio_path.write_text(json.dumps(self.portfolio), encoding="utf-8")
        record = self.open()
        self.assertEqual(record["number"], 1)
        self.assertEqual(record["legacy_event_at_capture"], 72)
        self.assertEqual(record["legacy_event_at_open"], 74)
        self.assertEqual(record["hard_cap"], 2)
        self.assertTrue(record["baseline_path"].endswith(".json.gz"))
        self.assertFalse(Path(record["baseline_path"]).is_absolute())
        self.assertEqual(record["flagship"]["owner"], "moonshot-parity")
        self.assertEqual({c["id"] for c in record["nonflagship_cards"]},
                         {"t1-card", "t2-card", "other-hard"})
        self.assertEqual(self.portfolio["round"], 74)

    def test_small_index_points_to_immutable_per_round_record_versions(self):
        self.open()
        index_path = self.ledger.path
        first_index = json.loads(index_path.read_text(encoding="utf-8"))
        first_entry = first_index["rounds"][0]
        self.assertNotIn("flagship", first_entry)
        self.assertLess(index_path.stat().st_size, 2000)
        first_doc = self.root / first_entry["record_path"]
        first_bytes = first_doc.read_bytes()
        self.assertEqual(fs.sha256_bytes(first_bytes), first_entry["record_sha256"])
        artifact = self.root / "flagship-note.txt"
        artifact.write_text("round one work artifact\n", encoding="utf-8")
        fs.log_work(self.ledger, self.root, 1, "moonshot-parity",
                    "Derived the signed multiplier identity and isolated its remaining congruence condition.",
                    "flagship-note.txt")
        second_index = json.loads(index_path.read_text(encoding="utf-8"))
        second_entry = second_index["rounds"][0]
        self.assertNotEqual(first_entry["record_path"], second_entry["record_path"])
        self.assertEqual(first_doc.read_bytes(), first_bytes)
        self.assertEqual(self.ledger.show()["rounds"][0]["flagship_logs"][0]["artifact"],
                         "flagship-note.txt")

    def test_inline_ledger_migration_keeps_an_immutable_source_copy(self):
        path = self.root / "state" / "RESEARCH_ROUNDS.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        inline = {"schema": fs.SCHEMA, "rounds": [{
            "number": 1, "status": "pending", "flagship": {"attempt_id": "FibonacciPrimes"},
            "flagship_logs": [], "verification": None,
        }]}
        original = (json.dumps(inline, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")
        path.write_bytes(original)
        ledger = fs.Ledger(path)
        ledger.update(lambda data: data["rounds"][0].update({"action": "Preserved on migration"}))
        index = json.loads(path.read_text(encoding="utf-8"))
        archive = self.root / index["migrations"][0]["path"]
        self.assertEqual(archive.read_bytes(), original)
        self.assertEqual(fs.sha256_file(archive), index["migrations"][0]["sha256"])
        self.assertEqual(ledger.show()["rounds"][0]["action"], "Preserved on migration")

    def test_open_rejects_more_than_one_third_hard_tasks(self):
        self.portfolio["parallelism"] = 3
        self.portfolio_path.write_text(json.dumps(self.portfolio), encoding="utf-8")
        # Refresh because the baseline pins the exact legacy state and source tree.
        with patch.object(fs, "_git_head", return_value=HEAD):
            fs.capture_baseline(self.root, self.portfolio_path,
                                "Find a signed multiplier route yielding a finite-field certificate.",
                                self.baseline_path, declaration_reader=self.declarations)
            with self.assertRaisesRegex(fs.RoundError, "one-third cap"):
                fs.open_round(self.ledger, self.root, self.portfolio_path,
                              self.baseline_path, "moonshot-parity",
                              declaration_reader=self.declarations)

    def test_open_requires_the_persistent_coordinator_reservation(self):
        self.portfolio.pop("flagship_seat")
        self.portfolio_path.write_text(json.dumps(self.portfolio), encoding="utf-8")
        with patch.object(fs, "_git_head", return_value=HEAD):
            fs.capture_baseline(self.root, self.portfolio_path,
                                "Find a signed multiplier route yielding a finite-field certificate.",
                                self.baseline_path, declaration_reader=self.declarations)
            with self.assertRaisesRegex(fs.RoundError, "Reserve the persistent"):
                fs.open_round(self.ledger, self.root, self.portfolio_path,
                              self.baseline_path, declaration_reader=self.declarations)

    def test_existing_theorem_cannot_be_credited_and_pending_is_allowed(self):
        record = self.open()
        with self.assertRaisesRegex(fs.RoundError, "existed at opening"):
            fs._new_theorem(self.root, fs.read_json(self.baseline_path), "MathGacha.old_result",
                            self.declarations)
        with self.assertRaisesRegex(fs.RoundError, "without fresh Lean"):
            fs.complete_round(self.ledger, self.root, record["number"], self.portfolio_path)
        self.assertEqual(self.ledger.show()["rounds"][0]["status"], "pending")

    def test_simulated_round_requires_real_artifacts_build_and_axioms(self):
        record = self.open()
        fresh = self.source_root / "Gacha" / "SignedRoute.lean"
        fresh.write_text(
            "import Gacha.Base\nnamespace MathGacha\n"
            "theorem signed_route_new : True := by trivial\nend MathGacha\n",
            encoding="utf-8")
        umbrella = self.source_root / "Gacha.lean"
        umbrella.write_text("import Gacha.Base\nimport Gacha.SignedRoute\n", encoding="utf-8")
        fs.log_work(self.ledger, self.root, 1, "moonshot-parity",
                    "Added the signed route theorem and checked its finite-field reduction.",
                    str(fresh.relative_to(self.root)))
        # Simulate a build and Lean response; the test does not start Lean.
        def fake_run(cmd, **kwargs):
            if cmd == ["lake", "build"]:
                return type("Result", (), {"returncode": 0, "stdout": "Build completed successfully.\n"})()
            if cmd[:3] == ["lake", "env", "lean"]:
                return type("Result", (), {
                    "returncode": 0,
                    "stdout": "'MathGacha.signed_route_new' does not depend on any axioms\n",
                })()
            raise AssertionError(cmd)
        with patch.object(fs.subprocess, "run", side_effect=fake_run):
            proof = fs.verify_round(self.ledger, self.root, 1, "MathGacha.signed_route_new",
                                    declaration_reader=self.declarations,
                                    axiom_parser=lambda output, expected:
                                    fs.parse_axiom_report(output, expected[0]),
                                    portfolio_path=self.portfolio_path)
        self.assertEqual(proof["theorem"], "MathGacha.signed_route_new")
        self.assertEqual(proof["build_exit_code"], 0)
        self.assertEqual(proof["axioms"], [])
        self.assertFalse(Path(proof["build_log"]["path"]).is_absolute())
        self.assertFalse(Path(proof["axiom_output"]["path"]).is_absolute())
        # One independent T1/T2 contribution is enough; other cards keep running.
        card = next(card for card in record["nonflagship_cards"] if card["tier"] == "T1")
        artifact = self.root / f"{card['id']}.txt"
        artifact.write_text(f"evidence for {card['id']}\n", encoding="utf-8")
        fs.log_work(self.ledger, self.root, 1, card["owner"],
                    f"Advanced {card['id']} by producing a round-specific research artifact.",
                    str(artifact.relative_to(self.root)), card_id=card["id"])
        done = fs.complete_round(self.ledger, self.root, 1, self.portfolio_path)
        self.assertEqual(done["status"], "complete")
        self.assertEqual(done["completion"]["theorem"], "MathGacha.signed_route_new")

    def test_unknown_axiom_blocks_credit(self):
        problems = fs.parse_axiom_report(
            "'MathGacha.x' depends on axioms: [propext, sorryAx]\n", "MathGacha.x")
        self.assertTrue(any("sorryAx" in problem for problem in problems))

    def test_repository_axiom_parser_accepts_real_zero_and_multiline_formats(self):
        project = Path(__file__).resolve().parents[2]
        self.assertEqual(fs.canonical_axiom_problems(
            project, "'MathGacha.zero' does not depend on any axioms\n", "MathGacha.zero"), [])
        self.assertEqual(fs.canonical_axiom_problems(
            project,
            "'MathGacha.multi' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n",
            "MathGacha.multi"), [])
        self.assertTrue(fs.canonical_axiom_problems(
            project, "'MathGacha.bad' depends on axioms: [propext, sorryAx]\n",
            "MathGacha.bad"))

    def test_failed_build_is_recorded_but_round_stays_pending(self):
        self.open()
        fresh = self.source_root / "Gacha" / "SignedRoute.lean"
        fresh.write_text("import Gacha.Base\nnamespace MathGacha\ntheorem signed_route_new : True := by trivial\nend MathGacha\n", encoding="utf-8")
        (self.source_root / "Gacha.lean").write_text("import Gacha.Base\nimport Gacha.SignedRoute\n", encoding="utf-8")
        fs.log_work(self.ledger, self.root, 1, "moonshot-parity",
                    "Added the signed route theorem and checked its finite-field reduction.",
                    str(fresh.relative_to(self.root)))
        def failed_build(cmd, **kwargs):
            self.assertEqual(cmd, ["lake", "build"])
            return type("Result", (), {"returncode": 1, "stdout": "synthetic build failure\n"})()
        with patch.object(fs.subprocess, "run", side_effect=failed_build):
            with self.assertRaisesRegex(fs.RoundError, "lake build failed"):
                fs.verify_round(self.ledger, self.root, 1, "MathGacha.signed_route_new",
                                declaration_reader=self.declarations,
                                portfolio_path=self.portfolio_path)
        round_record = self.ledger.show()["rounds"][0]
        self.assertEqual(round_record["status"], "pending")
        self.assertIsNone(round_record["verification"])
        self.assertEqual(round_record["verification_attempts"][0]["status"], "build_failed")


if __name__ == "__main__":
    unittest.main(verbosity=2)
