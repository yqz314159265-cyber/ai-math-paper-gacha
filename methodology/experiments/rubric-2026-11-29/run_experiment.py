#!/usr/bin/env python3
"""Reproduce the 2026-11-29 V1.2 rubric comparison from a pinned scout snapshot.

Example:
  python run_experiment.py --upstream PATH_TO_FORMAL_CONJECTURES --out PATH_FOR_RESULTS

If --upstream is omitted, use GACHA_UPSTREAM or engine.scout.DEFAULT_SOURCE.
The script writes compact metrics/specimens, not the complete 1,950-row corpus.
"""
from __future__ import annotations
import argparse
import hashlib
import json
import random
import re
import sys
from collections import Counter
from pathlib import Path
from typing import Any

REPO_ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(REPO_ROOT / "engine"))
import scout  # noqa: E402

EQUIVALENT_NAMED_PROBLEM = re.compile(
    r"(?:this\s+question\s+is\s+equivalent\s+to|"
    r"proved\s+this\s+to\s+be\s+equivalent\s+to)\s+"
    r"(?:the\s+)?[A-Z][A-Za-z0-9’'–-]*(?:\s+[A-Z][A-Za-z0-9’'–-]*){0,6}\s+"
    r"(?:conjecture|problem)\b",
    re.I | re.S,
)
DEVELOPMENT = {
    "OeisA51903.conjecture1": "reported V1.1 draw: explicit equivalence to Lehmer's totient problem",
    "Erdos951.erdos_951.variants.beurling": "reported V1.1 draw: little-o asymptotics force an exact prime-sequence identity",
}
CONTROL_NAMES = (
    "Erdos329.erdos_329.variants.converse_implication",
    "WeierstrassCurve.Affine.NumberField.strongBSD",
)
SAMPLE_SEED = 86766
MANUAL_NOTES = {
    "AndrewsCurtis.andrews_curtis_conjecture": "V1.1 T1 false-low signal: source directly names the Andrews–Curtis conjecture; V1.2 does not recognize direct named-conjecture statements.",
    "WeierstrassCurve.Affine.NumberField.strongBSD": "V1.1 T1 false-low signal: source names the strong Birch–Swinnerton-Dyer conjecture; no explicit equivalence or prime-sequence rigidity pattern.",
    "Erdos1083.erdos_1083": "V1.1 T2; asymptotic little-o statement over dimensions/sequences, but it does not identify the sequence with a canonical prime sequence, so the narrow V1.2 rule leaves it unchanged.",
    "Erdos329.erdos_329.variants.converse_implication": "Targeted control: docstring cites counterexamples to the consequent but says the implication's truth value is equivalent to an open Sidon-density question. V1.2 does not promote it because the relation is not phrased as equivalence to a named conjecture/problem.",
    "OeisA113258.conjecture": "T1 existential statement with a witness-shaped conclusion; the source excerpt alone does not determine whether a short witness is available.",
    "RamseyNumbers.ramsey_number_five_five": "T3 finite exact-value question with known bounds; a compact computational certificate may matter, but the statement alone does not estimate proof length.",
}


def get_docstring(source_text: str, masked: str, declaration_line: int) -> str:
    lines = masked.splitlines(keepends=True)
    decl_offset = sum(len(line) for line in lines[: declaration_line - 1])
    attr = masked.rfind("@[category research open", 0, decl_offset)
    if attr < 0:
        return ""
    docs = list(re.finditer(r"/--(.*?)-/", source_text[:attr], re.S))
    if not docs or source_text[docs[-1].end() : attr].strip():
        return ""
    return docs[-1].group(1).strip()


def sequence_rigidity(record: dict[str, Any]) -> bool:
    header, statement, doc = (
        record["declaration_header"], record["statement"], record["docstring"]
    )
    quantified_real_sequence = bool(
        re.search(r"∀\s*[A-Za-z]\w*\s*:\s*ℕ\s*→\s*ℝ", header)
    )
    little_o = bool(re.search(r"(?:=\s*o\s*\[|IsLittleO)", statement))
    filter_asymptotic = bool(
        re.search(r"(?:Filter|Tendsto|atTop|Eventually)", statement)
    )
    exact_prime_identity = bool(
        re.search(r"\ba\s*=\s*(?:Nat\.cast|fun|[^\n]{0,50}Nat\.Prime)", statement)
        or re.search(r"(?:must be|is) (?:the )?sequence of primes", doc, re.I)
    )
    return (
        quantified_real_sequence
        and little_o
        and filter_asymptotic
        and exact_prime_identity
    )


def assess_v12(record: dict[str, Any]) -> dict[str, bool]:
    equivalent = bool(EQUIVALENT_NAMED_PROBLEM.search(record["docstring"]))
    rigidity = sequence_rigidity(record)
    return {
        "equivalent_to_named_problem": equivalent,
        "asymptotic_sequence_rigidity": rigidity,
        "promote_to_T4": equivalent or rigidity,
    }


def public_record(record: dict[str, Any], corpus: list[dict[str, Any]]) -> dict[str, Any]:
    result = {k: record[k] for k in (
        "id", "name", "path", "line", "revision", "tier", "score",
        "declaration_header", "statement", "docstring"
    )}
    assessment = assess_v12(record)
    result.update({
        "v1_1_tier": record["tier"],
        "v1_1_score": record["score"],
        "v1_2_tier": "T4" if assessment["promote_to_T4"] else record["tier"],
        "v1_2_score": min(record["score"], 39) if assessment["promote_to_T4"] else record["score"],
        **assessment,
    })
    if record["name"] in MANUAL_NOTES:
        result["manual_review_note"] = MANUAL_NOTES[record["name"]]
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="pinned Formal Conjectures checkout (defaults to GACHA_UPSTREAM/scout default)")
    parser.add_argument("--out", type=Path, required=True, help="directory for compact JSON results")
    args = parser.parse_args()
    upstream = (args.upstream or scout.DEFAULT_SOURCE).expanduser().resolve()
    out = args.out.expanduser().resolve()
    out.mkdir(parents=True, exist_ok=True)

    scanned = scout.scan(upstream)
    if len(scanned) != 1950:
        raise SystemExit(f"expected 1,950 declarations, got {len(scanned)}")
    revisions = {r["revision"] for r in scanned}
    if revisions != {scout.PINNED_REVISION} or any(r["working_tree_dirty"] for r in scanned):
        raise SystemExit(f"expected clean pinned revision {scout.PINNED_REVISION}; got {sorted(revisions)}")
    _, formal_root = scout._formal_root(upstream)
    records = []
    for row in scanned:
        relative = row["path"].removeprefix("FormalConjectures/")
        path = formal_root / Path(*relative.split("/"))
        source = path.read_text(encoding="utf-8")
        masked = scout._mask_comments_and_strings(source)
        records.append({
            k: row[k] for k in (
                "id", "name", "path", "line", "revision", "tier", "score",
                "statement", "declaration_header", "question_value", "answer_placeholder"
            )
        } | {"docstring": get_docstring(source, masked, int(row["line"]))})
    canonical = json.dumps(records, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")
    corpus_sha256 = hashlib.sha256(canonical).hexdigest()
    by_name = {r["name"]: r for r in records}
    if len(by_name) != len(records):
        raise SystemExit("duplicate declaration names in frozen scan")

    before = Counter(r["tier"] for r in records)
    assessments = {r["name"]: assess_v12(r) for r in records}
    after = Counter(
        "T4" if assessments[r["name"]]["promote_to_T4"] else r["tier"]
        for r in records
    )
    promoted = [r for r in records if assessments[r["name"]]["promote_to_T4"]]
    dev_rows = [by_name[name] for name in DEVELOPMENT]
    rng = random.Random(SAMPLE_SEED)
    independent = []
    dev_names = set(DEVELOPMENT)
    for tier in ("T1", "T2", "T3", "T4"):
        eligible = [r for r in records if r["tier"] == tier and r["name"] not in dev_names]
        independent.extend(rng.sample(eligible, min(4, len(eligible))))
    controls = [by_name[name] for name in CONTROL_NAMES]

    result = {
        "experiment": "V1.2 conservative difficulty signal vs V1.1 surface-friction score",
        "source_revision": scout.PINNED_REVISION,
        "corpus_record_count": len(records),
        "canonical_full_corpus_sha256": corpus_sha256,
        "full_corpus_file_not_retained": True,
        "v1_1_tier_counts": dict(sorted(before.items())),
        "v1_2_proposed_tier_counts": dict(sorted(after.items())),
        "promoted_count": len(promoted),
        "promoted_fraction": len(promoted) / len(records),
        "promotion_specimens": [public_record(r, records) for r in promoted],
        "development_sample": [
            {"why_selected": DEVELOPMENT[r["name"]], **public_record(r, records)}
            for r in dev_rows
        ],
        "independent_sample_method": {
            "seed": SAMPLE_SEED,
            "size": len(independent),
            "selection": "four records per original tier, sampled with Python random.Random(seed); excludes the two development records",
        },
        "independent_sample": [public_record(r, records) for r in independent],
        "targeted_controls": [public_record(r, records) for r in controls],
        "rule_definition": {
            "named_equivalence": "docstring explicitly states that this question is equivalent to a named conjecture/problem, or that this formulation is proved equivalent to a named conjecture/problem",
            "sequence_rigidity": "header quantifies over a real sequence; statement includes little-o and Filter/Tendsto; conclusion exactly identifies the sequence with the primes",
            "effect": "cap adjusted score at 39 and assign T4; all other scores/tiers unchanged",
            "not_used": ["standalone conjecture/open/infinite keywords", "unbounded domain alone", "generic little-o or Filter occurrence"],
        },
        "caveat": "Corpus digest commits to reconstructed canonical rows; this compact output is not a cryptographic proof of mathematical difficulty. Human notes are qualitative specimen review.",
    }
    target = out / "results.json"
    target.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({
        "upstream_revision": scout.PINNED_REVISION,
        "records": len(records),
        "canonical_full_corpus_sha256": corpus_sha256,
        "v1_1_counts": dict(sorted(before.items())),
        "v1_2_counts": dict(sorted(after.items())),
        "promoted": [r["name"] for r in promoted],
        "independent_sample_size": len(independent),
        "result": str(target),
    }, ensure_ascii=False, indent=2))

if __name__ == "__main__":
    main()
