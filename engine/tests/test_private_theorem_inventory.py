"""Isolated unit tests for the scratch theorem-inventory audit patch."""
from __future__ import annotations

import hashlib
import importlib.util
import json
import sys
import tempfile
import unittest
from collections import Counter
from pathlib import Path

PATCH_ROOT = Path(__file__).resolve().parents[2]


def load_module(name: str, path: Path):
    spec = importlib.util.spec_from_file_location(name, path)
    if spec is None or spec.loader is None:
        raise RuntimeError(f"cannot import {path}")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


AUDIT = load_module("scratch_engine_audit", PATCH_ROOT / "engine" / "audit.py")
AXIOMS = load_module("scratch_scripts_audit", PATCH_ROOT / "scripts" / "audit.py")
COORDINATOR = load_module("scratch_coordinator", PATCH_ROOT / "engine" / "coordinator.py")


class ModuleTheoremInventoryTests(unittest.TestCase):
    def marker(self, module: str, index: int, name: str, private: bool = False,
               alias: str | None = None) -> str:
        return "AUDIT_OWN_THM_JSON::" + json.dumps({
            "module": module,
            "module_index": index,
            "kernel_name": name,
            "is_private": private,
            "private_alias": alias,
        }, separators=(",", ":"), ensure_ascii=False)

    def fixture_output(self) -> str:
        lines = [
            self.marker("M.One", 3, "M.One.public"),
            self.marker("M.One", 3, "_private.M.One.0.local", True, "M.One.local"),
            self.marker("M.One", 3, "M.shared"),
            "AUDIT_MODULE::M.One::3::3",
            self.marker("M.Two", 4, "M.shared"),
            "AUDIT_MODULE::M.Two::4::1",
            "'_private.M.One.0.local' does not depend on any axioms",
            "'M.One.public' does not depend on any axioms",
            "'M.shared' does not depend on any axioms",
            "'M.One.lockedDef' does not depend on any axioms",
        ]
        return "\n".join(lines) + "\n"

    def test_unique_reports_preserve_module_occurrences_and_match_lexical_names(self):
        names, inventory, axiom_output, problems = AUDIT._parse_owned_theorem_inventory(
            self.fixture_output(), ["M.One", "M.Two"],
            {("M.One", "M.One.public")}, Counter({("M.One", "M.One.local"): 1}))
        self.assertEqual(problems, [])
        self.assertEqual(names, ["M.One.public", "M.shared", "_private.M.One.0.local"])
        self.assertEqual(inventory["occurrence_count"], 4)
        self.assertEqual(inventory["theorem_count"], 3)
        self.assertEqual(len(inventory["occurrences"]), 4)
        self.assertEqual(AXIOMS.parse_axiom_output(
            axiom_output, names + ["M.One.lockedDef"]), [])

    def test_missing_or_wrong_module_lexical_name_fails(self):
        output = self.fixture_output()
        _, _, _, missing = AUDIT._parse_owned_theorem_inventory(
            output, ["M.One", "M.Two"], {("M.Wrong", "M.One.public")}, Counter())
        self.assertTrue(any("absent or misattributed" in p for p in missing))
        _, _, _, private_missing = AUDIT._parse_owned_theorem_inventory(
            output, ["M.One", "M.Two"], set(), Counter({("M.Two", "M.One.local"): 1}))
        self.assertTrue(any("private theorem alias" in p for p in private_missing))
        malformed = self.fixture_output().replace(
            '"private_alias":"M.One.local"', '"private_alias":7')
        _, _, _, malformed_problems = AUDIT._parse_owned_theorem_inventory(
            malformed, ["M.One", "M.Two"])
        self.assertTrue(any("private theorem lacks" in p for p in malformed_problems))

    def test_marker_count_duplicate_and_prefix_fail_closed(self):
        output = self.fixture_output()
        missing_module = output.replace("AUDIT_MODULE::M.One::3::3\n", "")
        self.assertTrue(AUDIT._parse_owned_theorem_inventory(
            missing_module, ["M.One", "M.Two"])[3])
        duplicate = output.replace(
            "AUDIT_MODULE::M.Two::4::1\n",
            self.marker("M.Two", 4, "M.shared") + "\nAUDIT_MODULE::M.Two::4::2\n")
        self.assertTrue(any("duplicate module-owned theorem occurrence" in p for p in
                            AUDIT._parse_owned_theorem_inventory(duplicate, ["M.One", "M.Two"])[3]))
        prefixed = "info: AUDIT_MODULE::M.One::3::3\n" + output
        _, _, retained, _ = AUDIT._parse_owned_theorem_inventory(prefixed, ["M.One", "M.Two"])
        self.assertTrue(AXIOMS.parse_axiom_output(retained, ["M.shared"]))

    def test_lean_identifiers_allow_question_and_bang_before_suffixes(self):
        for name in ("Nat.greedyHist_getElem?_eq", "Example.read!_spec", "Example.lookup?"):
            tokens = AUDIT.tokenize(name)
            self.assertEqual(AUDIT._read_name(tokens, 0), (name, len(tokens)))

    def test_apostrophe_name_and_multiline_axiom_list(self):
        name = "Projectivization.mk''.congr_simp"
        output = f"'{name}' depends on axioms:\n[propext,\n Classical.choice]\n"
        self.assertEqual(AXIOMS.parse_axiom_output(output, [name]), [])
        output = f"'{name}' does not depend on any axioms\n"
        self.assertEqual(AXIOMS.parse_axiom_output(output, [name]), [])


class ReceiptInventoryTests(unittest.TestCase):
    def inventory(self):
        inv = {
            "modules": [{"module": "M", "module_index": 2, "theorem_count": 1}],
            "occurrence_count": 1,
            "theorem_count": 1,
            "kernel_names": ["M.foo"],
            "occurrences": [{"module": "M", "module_index": 2,
                             "kernel_name": "M.foo", "is_private": False,
                             "private_alias": None}],
        }
        inv["sha256"] = hashlib.sha256(json.dumps(
            inv, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
        return inv

    def receipt(self, version: int):
        digest = hashlib.sha256(b"x").hexdigest()
        receipt = {
            "receipt_version": version, "status": "audit_passed", "claim_id": "c",
            "classification": "solved", "upstream_revision": "r",
            "source_name": "Original.foo", "source_path": "Original/Foo.lean",
            "source_anchor_sha256": "a" * 64, "source_dependency_sha256": {},
            "target_file": "attempts/Foo.lean", "target_name": "M.foo", "target_module": "M",
            "relation": "same", "manifest_path": "engine/claims.json",
            "manifest_sha256": "b" * 64, "audited_tree": "sha256:" + digest,
            "audit_inputs_sha256": "sha256:" + digest,
            "generated_probe_sha256": digest, "kernel_replays": [], "lake_build_exit": 0,
            "axiom_audit": {"status": "passed", "report_count": 1, "reported_names": ["M.foo"]},
        }
        if version == 2:
            receipt["declaration_inventory"] = self.inventory()
        return receipt

    def read(self, receipt):
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "receipt.json"
            path.write_text(json.dumps(receipt), encoding="utf-8")
            return COORDINATOR._read_receipt(path)

    def test_historical_v1_remains_readable_and_v2_passes(self):
        old = self.receipt(1)
        fresh = self.receipt(2)
        self.assertEqual(self.read(old)["receipt_version"], 1)
        self.assertEqual(self.read(fresh)["receipt_version"], 2)
        differences = [key for key in COORDINATOR.AUDIT_RECEIPT_FIELDS
                       if old.get(key) != fresh.get(key)]
        self.assertIn("receipt_version", differences)
        self.assertIn("declaration_inventory", differences)

    def test_v2_projection_occurrence_and_hash_tampering_fail(self):
        bad_projection = self.receipt(2)
        bad_projection["declaration_inventory"]["kernel_names"] = ["M.other"]
        with self.assertRaisesRegex(COORDINATOR.CoordinatorError, "projection"):
            self.read(bad_projection)

        bad_occurrence = self.receipt(2)
        bad_occurrence["declaration_inventory"]["occurrences"].append(
            dict(bad_occurrence["declaration_inventory"]["occurrences"][0]))
        bad_occurrence["declaration_inventory"]["occurrence_count"] = 2
        with self.assertRaisesRegex(COORDINATOR.CoordinatorError, "repeats an occurrence"):
            self.read(bad_occurrence)

        bad_hash = self.receipt(2)
        bad_hash["declaration_inventory"]["sha256"] = "0" * 64
        with self.assertRaises(COORDINATOR.CoordinatorError):
            self.read(bad_hash)


if __name__ == "__main__":
    unittest.main()
