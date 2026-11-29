from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch


ENGINE = Path(__file__).resolve().parents[1]
SPEC = importlib.util.spec_from_file_location("referee_material_under_test", ENGINE / "referee_material.py")
MATERIAL = importlib.util.module_from_spec(SPEC)
assert SPEC and SPEC.loader
SPEC.loader.exec_module(MATERIAL)


class FakeCoordinator:
    def __init__(self, state: dict):
        self.state = state

    def load_state(self, _path: Path) -> dict:
        return self.state


class RefereeMaterialTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.base = Path(self.tmp.name)
        self.root = self.base / "project"
        self.upstream = self.base / "formal-conjectures"
        self.root.mkdir()
        self.upstream.mkdir()
        (self.root / "engine").mkdir()
        (self.root / "state" / "referee-dispatch").mkdir(parents=True)
        (self.root / "attempts" / "a1" / "Local").mkdir(parents=True)
        (self.upstream / "FormalConjectures").mkdir()
        source = self.upstream / "FormalConjectures" / "Claim.lean"
        source.write_bytes(b"theorem claim : True := by trivial\n")
        subprocess.run(["git", "init", "-q"], cwd=self.upstream, check=True)
        subprocess.run(["git", "config", "user.email", "test@example.invalid"], cwd=self.upstream, check=True)
        subprocess.run(["git", "config", "user.name", "test"], cwd=self.upstream, check=True)
        subprocess.run(["git", "config", "core.autocrlf", "false"], cwd=self.upstream, check=True)
        subprocess.run(["git", "add", "."], cwd=self.upstream, check=True)
        subprocess.run(["git", "commit", "-qm", "fixture"], cwd=self.upstream, check=True)
        self.revision = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=self.upstream, text=True).strip()
        self.blob = subprocess.check_output(["git", "rev-parse", "HEAD:FormalConjectures/Claim.lean"], cwd=self.upstream, text=True).strip()
        self.old_upstream = os.environ.get("GACHA_UPSTREAM")
        os.environ["GACHA_UPSTREAM"] = str(self.upstream)

        self.state = {"upstream_revision": self.revision, "attempts": {
            "a1": {"id": "a1", "name": "Claim.claim", "path": "FormalConjectures/Claim.lean",
                   "evidence_ref": "attempts/a1/Candidate.lean"}}}
        claims = {"claims": [
            {"id": "c1", "source": {"name": "Claim.claim", "path": "FormalConjectures/Claim.lean",
                                       "statement": "True"},
             "target": {"file": "attempts/a1/Candidate.lean", "module": "Candidate"}},
            {"id": "unrelated", "source": {"name": "Other.x", "path": "Other.lean", "statement": "False"},
             "target": {"file": "Other.lean"}},
        ]}
        self._write_json(self.root / "engine" / "claims.json", claims)
        self._write_json(self.root / "state" / "SOURCES.json", {"revision": self.revision, "attempts": {
            "a1": {"source_name": "Claim.claim", "path": "FormalConjectures/Claim.lean", "git_blob": self.blob}}})
        self._write_json(self.root / "state" / "referee-dispatch" / "run-ledger.json", {
            "reviewer_dispatches": [{"attempt_id": "a1", "claim_id": "c1"}]})
        (self.root / "lakefile.toml").write_text(
            'name = "fixture"\ndefaultTargets = ["Candidate"]\n[leanOptions]\nwarningAsError = true\n'
            '[[lean_lib]]\nname = "Candidate"\nsrcDir = "attempts/a1"\n'
            '[[lean_lib]]\nname = "Unused"\nsrcDir = "attempts/unused"\n', encoding="utf-8")
        (self.root / "lake-manifest.json").write_text("{}\n", encoding="utf-8")
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.33.1\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "Candidate.lean").write_text(
            "import Local.Helper\n-- import Missing.Fake\n/- import Missing.Block /- nested -/ -/\nexample : True := by trivial\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "Local" / "Helper.lean").write_text(
            "import Local.Base\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "Local" / "Base.lean").write_text(
            "theorem base : True := by trivial\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "Unused.lean").write_text("axiom unused : False\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "verify.py").write_text("print('evidence')\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "REPORT.md").write_text("mutable report\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "REFEREE.md").write_text("reviewer notes\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "review.json").write_text("{}\n", encoding="utf-8")
        self.coord_patch = patch.object(MATERIAL, "_load_coordinator", return_value=FakeCoordinator(self.state))
        self.coord_patch.start()

    def tearDown(self) -> None:
        self.coord_patch.stop()
        if self.old_upstream is None:
            os.environ.pop("GACHA_UPSTREAM", None)
        else:
            os.environ["GACHA_UPSTREAM"] = self.old_upstream
        self.tmp.cleanup()

    @staticmethod
    def _write_json(path: Path, value: dict) -> None:
        path.write_text(json.dumps(value, ensure_ascii=False) + "\n", encoding="utf-8")

    def _review(self) -> dict:
        expected = MATERIAL.load_material(self.root, "a1")
        return expected

    def test_exact_transitive_inputs_and_self_authored_files_excluded(self) -> None:
        result = self._review()
        paths = {row["path"] for row in result["material"]["candidate_lean"]}
        self.assertEqual(paths, {"attempts/a1/Candidate.lean", "attempts/a1/Local/Helper.lean",
                                 "attempts/a1/Local/Base.lean"})
        evidence = {row["path"] for row in result["material"]["evidence"]}
        self.assertEqual(evidence, {"attempts/a1/verify.py"})
        builds = {row["path"] for row in result["material"]["build_inputs"]}
        self.assertIn("lakefile.toml#build-config", builds)
        self.assertIn("engine/claims.json#c1", builds)
        self.assertNotIn("lakefile.toml", builds)

    def test_case_specific_evidence_is_signed_and_checked(self) -> None:
        directory = self.root / "attempts/a1"
        evidence = directory / "probe-output.json"
        evidence.write_text("[]", encoding="utf-8")
        manifest = directory / "review-inputs.json"
        self._write_json(manifest, {"files": ["probe-output.json"]})
        review = self._review()
        paths = {row["path"] for row in review["material"]["evidence"]}
        self.assertEqual(paths, {"attempts/a1/verify.py", "attempts/a1/probe-output.json",
                                 "attempts/a1/review-inputs.json"})
        evidence.write_text("[1]", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "material differs"):
            MATERIAL.verify_material(self.root, "a1", review)
        for invalid in ("../a1/verify.py", "Candidate.lean", "REPORT.md", "REFEREE.md"):
            self._write_json(manifest, {"files": [invalid]})
            with self.subTest(invalid=invalid), self.assertRaises(ValueError):
                self._review()

    def test_unrelated_claim_library_and_report_changes_do_not_stale(self) -> None:
        before = self._review()
        claims = json.loads((self.root / "engine" / "claims.json").read_text(encoding="utf-8"))
        claims["claims"][1]["source"]["statement"] = "changed unrelated claim"
        self._write_json(self.root / "engine" / "claims.json", claims)
        with (self.root / "lakefile.toml").open("a", encoding="utf-8") as stream:
            stream.write('\n[[lean_lib]]\nname = "NewUnrelated"\nsrcDir = "attempts/new"\n')
        (self.root / "attempts" / "a1" / "REPORT.md").write_text("changed report\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "REFEREE.md").write_text("changed reviewer notes\n", encoding="utf-8")
        (self.root / "attempts" / "a1" / "review.json").write_text('{"changed":true}\n', encoding="utf-8")
        self.assertEqual(before, self._review())

    def test_transitive_change_is_rejected_and_line_endings_are_portable(self) -> None:
        review = self._review()
        helper = self.root / "attempts" / "a1" / "Local" / "Helper.lean"
        helper.write_bytes(b"import Local.Base\r\n")
        self.assertEqual(review, self._review())
        MATERIAL.verify_material(self.root, "a1", review)
        helper.write_text("import Local.Base\n-- changed\n", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "material differs"):
            MATERIAL.verify_material(self.root, "a1", review)


if __name__ == "__main__":
    unittest.main()
