from __future__ import annotations

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from engine import scout


class ScoutRegressionTests(unittest.TestCase):
    def _git_repo(self, root: Path, source_text: str) -> Path:
        (root / "FormalConjectures").mkdir(parents=True)
        source = root / "FormalConjectures" / "Sample.lean"
        source.write_text(source_text, encoding="utf-8")
        subprocess.run(["git", "init", "-q", str(root)], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.email", "scout-test@example.invalid"], check=True)
        subprocess.run(["git", "-C", str(root), "config", "user.name", "Scout regression"], check=True)
        subprocess.run(["git", "-C", str(root), "add", "FormalConjectures/Sample.lean"], check=True)
        subprocess.run(["git", "-C", str(root), "commit", "-qm", "fixture"], check=True)
        return source

    def test_fixed_snapshot_count_ids_scores_and_unicode_names(self) -> None:
        if not scout.DEFAULT_SOURCE.is_dir():
            self.skipTest("local pinned Formal Conjectures snapshot is unavailable")
        records = scout.scan(scout.DEFAULT_SOURCE)
        by_name = {record["name"]: record for record in records}
        self.assertEqual(len(records), 1950)
        self.assertEqual(len({record["id"] for record in records}), 1950)
        self.assertEqual(
            {tier: sum(record["tier"] == tier for record in records) for tier in ("T1", "T2", "T3", "T4")},
            {"T1": 1298, "T2": 367, "T3": 189, "T4": 96},
        )
        self.assertEqual(sum(record["question_value"] for record in records), 229)
        self.assertEqual(sum(record["answer_placeholder"] for record in records), 229)
        expected = {
            "FibonacciPrimes.fib_primes_infinite": ("7b0ecb4539909b51d8e8", "T1", 85),
            "CarmichaelTotient.charmichaelTotient": ("263f19a845b71927029c", "T1", 93),
            "Erdos1056.erdos_1056": ("bbac7e59bef85c973118", "T1", 86),
            "WrittenOnTheWallII.GraphConjecture133.conjecture133": ("8e3c9487a4d9978149fd", "T3", 58),
        }
        for name, (identifier, tier, score) in expected.items():
            with self.subTest(name=name):
                self.assertIn(name, by_name)
                record = by_name[name]
                self.assertEqual((record["id"], record["tier"], record["score"]), (identifier, tier, score))
                self.assertEqual(record["revision"], scout.PINNED_REVISION)
                self.assertFalse(record["working_tree_dirty"])
        graph = by_name["WrittenOnTheWallII.GraphConjecture133.conjecture133"]
        self.assertIn("(G : SimpleGraph α)", graph["declaration_header"])
        self.assertIn("let rad := G.radius.toNat", graph["statement"])
        self.assertIn("let cC4 : ℕ := if hasC4 then 0 else 1", graph["statement"])
        self.assertTrue(graph["declaration_header"].endswith(":= by"))
        zeta = [r["name"] for r in records if r["name"].startswith("RiemannZetaMoments.moment_isEquiv")]
        self.assertEqual(len(zeta), len(set(zeta)))
        self.assertIn("RiemannZetaMoments.moment_isEquiv₃", zeta)
        self.assertIn("RiemannZetaMoments.moment_isEquiv₄", zeta)
        self.assertIn("RiemannZetaMoments.moment_isEquivₖ", zeta)
        target = by_name["Erdos1189.erdos_1189.parts.iii"]
        self.assertTrue(target["question_value"])
        self.assertEqual(target["answer_name"], "erdos_1189.parts.iii.answer")
        self.assertTrue(target["answer_placeholder"])
        self.assertEqual((target["tier"], target["score"]), ("T3", 44))
        coordinator_names = {row["name"] for row in scout.scan_for_coordinator(scout.DEFAULT_SOURCE)}
        self.assertTrue(set(expected).isdisjoint(coordinator_names))

    def test_full_binders_local_lets_and_sorry_are_not_scored_as_proof(self) -> None:
        source_text = """namespace Sample
def target.answer : Nat := sorry
@[category research open]
theorem graph {α : Type} (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
  let rad := G.radius.toNat
  let count := if G.Adj x y then 1 else 0
  (rad : ℝ) + count ≤ 8 := by
  sorry
@[category research open]
theorem direct : True := sorry
@[category research solved]
theorem solved : False := by sorry
end Sample
"""
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            self._git_repo(root, source_text)
            records = scout.scan(root)
        self.assertEqual([r["name"] for r in records], ["Sample.graph", "Sample.direct"])
        graph, direct = records
        self.assertIn("(G : SimpleGraph α)", graph["declaration_header"])
        self.assertIn("(h : G.Connected)", graph["declaration_header"])
        self.assertIn("let count := if G.Adj x y then 1 else 0", graph["statement"])
        self.assertTrue(direct["declaration_header"].endswith(":= sorry"))
        for record in records:
            self.assertNotIn("sorry", record["statement"])
            self.assertNotIn("sorry", json.dumps(record["score_details"]))
        self.assertEqual(graph["score_details"]["features"]["parameter_binder_count"], 4)

    def test_ambiguous_local_tactic_let_fails_closed(self) -> None:
        masked = scout._mask_comments_and_strings(
            "theorem x : let p := by exact True.intro; p := by sorry"
        )
        declaration = scout._DECLARATION.search(masked)
        self.assertIsNotNone(declaration)
        with self.assertRaisesRegex(ValueError, "Ambiguous local"):
            scout._extract_header(masked, masked, declaration.start(), declaration.end())

    def test_dirty_tracked_source_gets_worktree_fingerprint_untracked_is_ignored(self) -> None:
        source_text = "namespace Sample\n@[category research open]\ntheorem x : True := by sorry\nend Sample\n"
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            source = self._git_repo(root, source_text)
            clean = scout.scan(root)[0]
            untracked = root / "FormalConjectures" / "Scratch.lean"
            untracked.write_text("@[category research open]\ntheorem scratch : False := by sorry\n", encoding="utf-8")
            still_clean = scout.scan(root)
            self.assertEqual(len(still_clean), 1)
            self.assertEqual(still_clean[0]["revision"], clean["revision"])
            self.assertFalse(still_clean[0]["working_tree_dirty"])
            source.write_text(source_text.replace("True", "False"), encoding="utf-8")
            dirty = scout.scan(root)[0]
        self.assertTrue(dirty["working_tree_dirty"])
        self.assertTrue(dirty["revision"].startswith(dirty["base_revision"] + "+worktree:"))
        self.assertNotEqual(dirty["id"], clean["id"])

    def test_portfolio_deduplicates_exact_source_family_and_persistent_draws(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "FormalConjectures").mkdir()
            (root / "FormalConjectures" / "Family.lean").write_text(
                "namespace Family\n@[category research open]\ntheorem base : True := by sorry\n"
                "@[category research open]\ntheorem variant : True := by sorry\nend Family\n",
                encoding="utf-8",
            )
            records = scout.scan(root)
            portfolio = root / "PORTFOLIO.json"
            portfolio.write_text(json.dumps({"attempts": {"base": {
                "id": records[0]["id"], "name": records[0]["name"],
                "source": {"path": str(root / records[0]["path"])},
            }}}), encoding="utf-8")
            self.assertEqual(scout._filter_seen(records, portfolio), [])

            other = root / "FormalConjectures" / "Other.lean"
            other.write_text("namespace Other\n@[category research open]\ntheorem one : True := by sorry\nend Other\n", encoding="utf-8")
            history = root / "history.json"
            first = scout.draw_candidate(root, 17, history, portfolio_path=root / "missing.json")
            second = scout.draw_candidate(root, 17, history, portfolio_path=root / "missing.json")
            self.assertNotEqual(first["id"], second["id"])
            with self.assertRaises(LookupError):
                scout.draw_candidate(root, 17, history, portfolio_path=root / "missing.json")

    def test_coordinator_adapter_preserves_all_four_tiers(self) -> None:
        fixture = [
            {"id": f"candidate-{i}", "name": f"P.t{i}", "path": f"FormalConjectures/P{i}.lean",
             "namespace": "P", "tier": f"T{i+1}", "score": 90-i, "revision": "rev"}
            for i in range(4)
        ]
        with patch.object(scout, "scan", return_value=fixture):
            rows = scout.scan_for_coordinator("unused")
        self.assertEqual([row["tier"] for row in rows], ["T1", "T2", "T3", "T4"])
        self.assertTrue(all(row["upstream_revision"] == "rev" for row in rows))


if __name__ == "__main__":
    unittest.main()
