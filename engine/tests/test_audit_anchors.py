"""Negative regression tests for exact source anchors and related locks."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


REPO = Path(__file__).resolve().parents[2]
SPEC = importlib.util.spec_from_file_location("gacha_engine_audit_tests", REPO / "engine" / "audit.py")
assert SPEC is not None and SPEC.loader is not None
audit = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = audit
SPEC.loader.exec_module(audit)


class AuditAnchorNegativeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory(prefix="audit-anchor-fixture-")
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / "target"
        self.upstream = self.base / "upstream"
        self.root.mkdir()
        self.upstream.mkdir()

        (self.root / "scripts").mkdir()
        (self.root / "attempts").mkdir()
        (self.root / "scripts" / "audit.py").write_text(
            (REPO / "scripts" / "audit.py").read_text(encoding="utf-8"), encoding="utf-8"
        )

        envelope = json.loads((REPO / "engine" / "claims.json").read_text(encoding="utf-8"))
        self.claim = copy.deepcopy(
            next(c for c in envelope["claims"] if c["id"] == "Erdos1056.erdos_1056")
        )
        self.source = self.claim["source"]
        self.dep_text = self.source["dependencies"][0]["text"]
        self.claim["source"]["dependencies"][0]["target_file"] = "attempts/Target.lean"

        (self.root / "attempts" / "Target.lean").write_text(
            "namespace Target\n" + self.dep_text + "\nend Target\n", encoding="utf-8"
        )
        source_rel = Path(self.source["path"])
        source_path = self.upstream / source_rel
        source_path.parent.mkdir(parents=True)
        source_path.write_text(self._original_source(), encoding="utf-8")

        binder_path = self.upstream / "FormalConjectures" / "Synthetic" / "Binder.lean"
        binder_path.parent.mkdir(parents=True)
        binder_path.write_text(
            "namespace Synthetic\n"
            "theorem withBinder {n : ℕ} (hn : 0 < n) : 0 < n := by\n"
            "  exact hn\n"
            "end Synthetic\n",
            encoding="utf-8",
        )

        replay_path = self.upstream / "FormalConjecturesForMathlib" / "SyntheticReplay.lean"
        replay_path.parent.mkdir(parents=True)
        replay_path.write_text(
            "open Nat\n"
            "def HasMulVCNDimAtMost (x : ℕ) : Prop := x = x\n",
            encoding="utf-8",
        )
        self.revision = self._commit_upstream()
        self.manifest_path = self.root / "claims.json"
        self.core = audit._load_core(self.root)

    def _original_source(self) -> str:
        context = self.source.get("context", "")
        begin = self.source["begin"]
        statement = self.source["statement"]
        namespace = self.source["name"].rsplit(".", 1)[0]
        return (
            context
            + f"namespace {namespace}\n"
            + self.dep_text
            + "\n"
            + begin
            + statement
            + " := by\n  sorry\n"
            + f"end {namespace}\n"
        )

    def _commit_upstream(self) -> str:
        subprocess.run(["git", "-C", str(self.upstream), "init", "-q"], check=True)
        subprocess.run(
            ["git", "-C", str(self.upstream), "-c", "user.name=Audit Test", "-c",
             "user.email=audit-test@example.invalid", "add", "-A"],
            check=True,
        )
        subprocess.run(
            ["git", "-C", str(self.upstream), "-c", "user.name=Audit Test", "-c",
             "user.email=audit-test@example.invalid", "commit", "-qm", "fixture"],
            check=True,
        )
        return subprocess.run(
            ["git", "-C", str(self.upstream), "rev-parse", "HEAD"],
            check=True,
            text=True,
            capture_output=True,
        ).stdout.strip()

    def _manifest(self, claim: dict | None = None) -> dict:
        return {
            "schema_version": 1,
            "upstream_revision": self.revision,
            "imports": [],
            "claims": [copy.deepcopy(self.claim if claim is None else claim)],
        }

    def _validate(self, manifest: dict) -> None:
        self.manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        audit._validate_manifest(self.root, self.manifest_path, self.upstream, self.core)

    def test_truncated_statement_cannot_drop_the_final_conjunct(self) -> None:
        self._validate(self._manifest())
        claim = copy.deepcopy(self.claim)
        statement = claim["source"]["statement"]
        claim["source"]["statement"] = statement.split("AllModProdEqualsOne", 1)[0].rstrip().rstrip(",")
        with self.assertRaisesRegex(ValueError, "does not extend to the declaration's `:=` proof boundary"):
            self._validate(self._manifest(claim))

    def test_comment_only_pseudo_declaration_is_rejected(self) -> None:
        claim = copy.deepcopy(self.claim)
        path = self.upstream / claim["source"]["path"]
        context = claim["source"].get("context", "")
        namespace = claim["source"]["name"].rsplit(".", 1)[0]
        dep = claim["source"]["dependencies"][0]["text"]
        path.write_text(
            context + f"namespace {namespace}\n" + dep + "\n/-\n"
            + claim["source"]["begin"] + claim["source"]["statement"]
            + " := by\n  sorry\n-/\nend " + namespace + "\n",
            encoding="utf-8",
        )
        manifest = self._manifest(claim)
        manifest["upstream_revision"] = self._commit_upstream()
        with self.assertRaisesRegex(ValueError, "occurs in a comment or string"):
            self._validate(manifest)

    def test_omitted_explicit_binder_is_rejected(self) -> None:
        claim = copy.deepcopy(self.claim)
        claim["source"] = {
            "name": "Synthetic.withBinder",
            "path": "FormalConjectures/Synthetic/Binder.lean",
            "begin": "theorem withBinder {n : ℕ} (hn : 0 < n) : ",
            "statement": "0 < n",
            "probe_binders": "",
            "dependencies": [],
        }
        with self.assertRaisesRegex(ValueError, "complete explicit source binder telescope"):
            self._validate(self._manifest(claim))

    def test_modified_local_dependency_body_is_rejected(self) -> None:
        self._validate(self._manifest())
        target = self.root / "attempts" / "Target.lean"
        target.write_text(target.read_text(encoding="utf-8").replace("∀ i : Fin k", "∀ i : Fin (k + 1)"),
                          encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "must exactly match its pinned source body"):
            self._validate(self._manifest())

    def test_unreviewed_replay_shape_is_rejected(self) -> None:
        claim = copy.deepcopy(self.claim)
        claim["replay"] = {
            "path": "FormalConjecturesForMathlib/SyntheticReplay.lean",
            "text": "def HasMulVCNDimAtMost (x : ℕ) : Prop := x = x",
            "context": "open Nat\n",
            "import": "Mathlib.Tactic",
            "kind": "arbitrary_replay",
            "target_name": "SyntheticReplay.Target",
            "support": [],
        }
        with self.assertRaisesRegex(ValueError, "only the reviewed Mathlib `to_additive_rfl_v1` replay shape is supported"):
            self._validate(self._manifest(claim))


class AuditInputsDigestTests(unittest.TestCase):
    def test_probe_encodings_and_lean_newlines_have_stable_digest(self) -> None:
        with tempfile.TemporaryDirectory(prefix="audit-digest-fixture-") as temp:
            root = Path(temp)
            manifest_path = root / "engine" / "claims.json"
            manifest_path.parent.mkdir()
            manifest_path.write_text('{"claims": []}\n', encoding="utf-8")
            lean_path = root / "attempts" / "Probe.lean"
            lean_path.parent.mkdir()
            lean_text = "theorem replay : True := by\n  trivial\n"
            lean_path.write_bytes(lean_text.replace("\n", "\r\n").encode("utf-8"))

            probe = "example : True := by\n  trivial\n"
            probe_sha = hashlib.sha256(probe.encode("utf-8")).hexdigest()
            from_text = audit.audit_inputs_digest(root, manifest_path, generated_probe=probe)
            from_sha = audit.audit_inputs_digest(
                root, manifest_path, generated_probe_sha256=probe_sha
            )
            self.assertEqual(from_text, from_sha)

            changed_probe = probe + "-- different generated source\n"
            self.assertNotEqual(
                from_text,
                audit.audit_inputs_digest(root, manifest_path, generated_probe=changed_probe),
            )

            lean_path.write_text(lean_text, encoding="utf-8", newline="\n")
            from_lf_checkout = audit.audit_inputs_digest(
                root, manifest_path, generated_probe=probe
            )
            self.assertEqual(from_text, from_lf_checkout)


if __name__ == "__main__":
    unittest.main()
