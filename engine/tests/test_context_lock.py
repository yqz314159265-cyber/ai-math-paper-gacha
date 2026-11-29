"""Python-only regressions for source context and probe prelude locks."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path
import sys
import unittest


ROOT = Path(__file__).resolve().parents[2]


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


audit = load_module("context_lock_audit", ROOT / "engine" / "audit.py")
scout = load_module("context_lock_scout", ROOT / "engine" / "scout.py")


class SourceContextLockTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.core = audit._load_core(ROOT)

    def test_open_in_scope_consumed_by_previous_declaration_is_not_inherited(self):
        text = (
            "open scoped Classical in\n"
            "/-- first proposition --/\n"
            "@[category research open]\n"
            "theorem conjecture1 : True := by\n  trivial\n\n"
            "/-- next proposition --/\n"
            "@[category research open]\n"
            "theorem conjecture2 : True := by\n  trivial\n"
        )
        begin = "theorem conjecture2 : "
        source = {"begin": begin, "statement": "True", "context": ""}
        position = text.index(begin)
        self.assertFalse(audit.validate_context_lock(self.core, text, source, position, "second"))

    def test_open_in_scope_that_may_wrap_audited_declaration_fails_closed(self):
        text = "open scoped Classical in\n/-- proposition --/\ntheorem target : True := by\n  trivial\n"
        begin = "theorem target : "
        source = {"begin": begin, "statement": "True"}
        with self.assertRaisesRegex(ValueError, "local open-in scope may apply"):
            audit.validate_context_lock(self.core, text, source, text.index(begin), "ambiguous")

    def test_global_scoped_open_remains_exactly_locked(self):
        line = "open scoped EuclideanGeometry Pointwise\n"
        text = line + "namespace Example\nlemma target : True := by\n  trivial\nend Example\n"
        source = {"context": line}
        self.assertTrue(audit.validate_context_lock(self.core, text, source, text.index("lemma target"), "vcdim"))

    def test_probe_prelude_only_replays_exact_locked_open_commands(self):
        source = {
            "context": "open scoped EuclideanGeometry Pointwise\n",
            "probe_prelude": ["open scoped EuclideanGeometry Pointwise"],
        }
        self.assertEqual(audit.validate_probe_prelude(source, "vcdim"), source["probe_prelude"])
        for injected in ("by exact rfl", "open scoped Classical", "open scoped Classical in"):
            with self.subTest(injected=injected), self.assertRaises(ValueError):
                audit.validate_probe_prelude({"context": source["context"], "probe_prelude": [injected]}, "bad")
        with self.assertRaisesRegex(ValueError, "must occur exactly"):
            audit.validate_probe_prelude(
                {"context": "", "probe_prelude": ["open scoped EuclideanGeometry Pointwise"]}, "unlocked"
            )

    def test_all_manifest_claims_validate_and_oeis86766_has_no_classical_context(self):
        manifest_path = ROOT / "engine" / "claims.json"
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
        _, checks, _ = audit._validate_manifest(
            ROOT, manifest_path, scout.DEFAULT_SOURCE, self.core
        )
        self.assertCountEqual((check["id"] for check in checks),
                              (claim["id"] for claim in manifest["claims"]))
        by_id = {check["id"]: check for check in checks}
        self.assertFalse(by_id["OeisA86766.conjecture2"]["context_locked"])
        self.assertFalse(by_id["OeisA86766.conjecture2"]["probe_prelude"])
        self.assertTrue(by_id["VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3"]["context_locked"])
        self.assertEqual(
            by_id["VCDimConvex.hasAddVCNDimAtMost_two_two_of_convex_r3"]["probe_prelude"],
            ["open scoped EuclideanGeometry Pointwise"],
        )


if __name__ == "__main__":
    unittest.main(verbosity=2)
