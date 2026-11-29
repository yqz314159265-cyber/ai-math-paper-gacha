import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ENGINE = Path(__file__).resolve().parents[1]


class DispatchTest(unittest.TestCase):
    def test_real_worker_runs_and_releases_a_draw(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            upstream = root / "upstream"
            source = upstream / "FormalConjectures/Example.lean"
            source.parent.mkdir(parents=True)
            source.write_text("@[category research open]\ntheorem trial : True := by trivial\n",
                              encoding="utf-8")
            subprocess.run(["git", "init", "-q", str(upstream)], check=True)
            subprocess.run(["git", "-C", str(upstream), "add", "."], check=True)
            subprocess.run(["git", "-C", str(upstream), "-c", "user.name=Fixture", "-c",
                            "user.email=fixture@example.invalid", "commit", "-qm", "fixture"], check=True)
            revision = subprocess.check_output(["git", "-C", str(upstream), "rev-parse", "HEAD"], text=True).strip()
            state = root / "state/PORTFOLIO.json"
            subprocess.run([sys.executable, str(ENGINE / "coordinator.py"), "init", "--state", str(state),
                            "--parallelism", "3", "--seed", "sample", "--upstream-revision", revision],
                           check=True, capture_output=True)
            worker = root / "worker.py"
            worker.write_text(
                "import json, sys\nr = json.load(sys.stdin)\n"
                "print(json.dumps(dict(attempt_id=r['attempt']['id'], route='fixture calculation', "
                "action='exhausted small case', next_action='check the next bound', disposition='release')))\n",
                encoding="utf-8")
            subprocess.run([sys.executable, str(ENGINE / "dispatch.py"), "--state", str(state),
                            "--upstream", str(upstream), "--runtime", str(root), "--worker", "actual",
                            "--", sys.executable, str(worker)], check=True, capture_output=True)
            portfolio = json.loads(state.read_text(encoding="utf-8"))
            attempt, = portfolio["attempts"].values()
            self.assertEqual(attempt["actual_status"], "paused")
            self.assertIsNone(attempt["owner"])
            self.assertEqual(attempt["next_action"], "check the next bound")
            self.assertEqual(len(list((root / "worker-turns").glob("*/response.json"))), 1)


if __name__ == "__main__":
    unittest.main()
