import importlib.util
import json
from pathlib import Path
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[2]
spec = importlib.util.spec_from_file_location("dashboard", ROOT / "engine" / "dashboard.py")
dashboard_module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(dashboard_module)


class DashboardTests(unittest.TestCase):
    def test_round_dashboard_has_direction_conclusion_and_lean_columns(self):
        portfolio = json.loads((ROOT / "state" / "PORTFOLIO.json").read_text(encoding="utf-8"))
        output = dashboard_module.dashboard(portfolio, ROOT)
        self.assertIn("方向 | 已证结论与证据范围 | Lean 文件", output)
        for attempt_id in portfolio["attempts"]:
            self.assertIn(attempt_id, output)
        display = json.loads((ROOT / "engine" / "display.json").read_text(encoding="utf-8"))
        for entry in display.values():
            self.assertTrue(entry["direction"])
            self.assertTrue(entry["conclusion"])
            self.assertIsInstance(entry.get("lean_files", []), list)
            for relative in entry.get("lean_files", []):
                self.assertTrue((ROOT / relative).is_file(), relative)

        for identifier, entry in display.items():
            row = next(line for line in output.splitlines()
                       if line.startswith("| ") and (f"[{identifier}]" in line or f"| {identifier} |" in line))
            self.assertIn(dashboard_module.cell(entry["conclusion"]), row)
            self.assertIn(f"| {portfolio['attempts'][identifier]['validation_status']} |", row)
            for relative in entry.get("lean_files", []):
                self.assertIn(f"({relative})", row)

    def test_unindexed_new_attempt_renders_and_discovers_lean_file(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            lean = root / "attempts" / "new-attempt" / "Proof.lean"
            lean.parent.mkdir(parents=True)
            lean.write_text("theorem localFact : True := True.intro\n", encoding="utf-8")
            portfolio = {
                "version": 1,
                "round": 2,
                "parallelism": 3,
                "attempts": {
                    "new-attempt": {
                        "id": "new-attempt",
                        "tier": "T1",
                        "name": "New.conjecture",
                        "validation_status": "Partial",
                        "next_action": "Inspect the newly discovered theorem statement",
                    }
                },
            }
            rendered = dashboard_module.dashboard(portfolio, root)
            self.assertIn("本轮工作方向（待核验）", rendered)
            self.assertIn("暂无静态报告索引", rendered)
            self.assertIn("[Proof.lean](attempts/new-attempt/Proof.lean)", rendered)


if __name__ == "__main__":
    unittest.main(verbosity=2)
