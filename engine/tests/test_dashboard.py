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
        self.assertIn("n=9", output)
        display = json.loads((ROOT / "engine" / "display.json").read_text(encoding="utf-8"))
        for entry in display.values():
            self.assertTrue(entry["direction"])
            self.assertTrue(entry["conclusion"])
            self.assertIsInstance(entry.get("lean_files", []), list)
            for relative in entry.get("lean_files", []):
                self.assertTrue((ROOT / relative).is_file(), relative)

        primorial = display["OEIS-A189409"]["conclusion"]
        vcdim = display["VCDimConvex_two_two_R3"]["conclusion"]
        self.assertIn("1,445", primorial)
        self.assertNotIn("审计仍待完成", primorial)
        self.assertIn("1,445", vcdim)
        self.assertNotIn("整仓审计待核", vcdim)
        a86766 = display["OeisA86766_conjecture2"]["conclusion"]
        self.assertIn("前 300 项", a86766)
        self.assertIn("尚无 Lean 证书", a86766)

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
