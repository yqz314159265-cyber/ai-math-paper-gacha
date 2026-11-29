import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "engine"))
from referee_kernel import check_transcript
from audit import _load_core


class RawTranscriptTests(unittest.TestCase):
    def setUp(self):
        self.parse = _load_core(ROOT).parse_axiom_output
        self.receipt = {"source_revision": "rev", "source_path": "Example.lean",
                        "source_anchor_sha256": "f" * 64, "target_name": "Example.main",
                        "relation": "same", "axiom_audit": {"reported_names": ["Example.main", "Example.aux"]},
                        "declaration_inventory": {"theorem_count": 2}}
        self.raw = ("Raw #print axioms output:\n"
                    "'Example.main' depends on axioms: [propext,\n Quot.sound]\n"
                    "'Example.aux' does not depend on any axioms\n"
                    "Source lock: rev:Example.lean sha256=" + "f" * 64 + " -> Example.main (same)\n"
                    "Audit passed: lake build; 1 source claims; 2 axiom reports; 2 Lean files scanned; "
                    "2 module-owned theorem constants inventoried.\n")

    def test_accepts_full_transcript(self):
        check_transcript(self.raw, self.receipt, self.parse)

    def test_rejects_spliced_claim_and_forbidden_or_incomplete_output(self):
        for before, after in [("Quot.sound", "untrusted"), ("'Example.aux'", "'Else.aux'"),
                              ("(same)", "(negation)"), ("2 axiom reports", "1 axiom reports"),
                              ("rev:Example", "wrong:Example"), ("Audit passed", "Audit skipped")]:
            with self.subTest(changed=before), self.assertRaises(ValueError):
                check_transcript(self.raw.replace(before, after), self.receipt, self.parse)
