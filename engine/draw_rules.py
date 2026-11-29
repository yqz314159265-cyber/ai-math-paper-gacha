"""Deterministic preference tagging and shortlist construction for coordinator draws."""

from __future__ import annotations

import hashlib
import json
import random
import re
from typing import Any


PREFERENCE_RULE_VERSION = "math-topics-keywords-v1"
PREFERRED_TOPICS: dict[str, tuple[str, ...]] = {
    "number_theory": (
        r"prime", r"divisib", r"coprime", r"gcd", r"congru", r"modulo",
        r"fermat", r"mersenne", r"fibonacci", r"integer factor", r"arithmetic progression",
    ),
    "graph_theory": (
        r"graph", r"vertex", r"vertices", r"edge", r"planar", r"clique",
        r"chromatic", r"hamilton", r"matching", r"tree",
    ),
    "combinatorics": (
        r"combinator", r"ramsey", r"coloring", r"colouring", r"partition",
        r"permutation", r"covering", r"design", r"matching", r"subset", r"finite set",
    ),
    "inequalities": (r"inequal", r"≥", r"≤", r"\\le", r"\\ge"),
}


def _canonical_bytes(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode("utf-8")


def _pool_digest(candidates: list[dict[str, Any]]) -> str:
    return hashlib.sha256(_canonical_bytes(candidates)).hexdigest()


def _v1_compatible_id_digest(candidate_ids: list[str]) -> str:
    """Keep the original all-eligible-ID digest encoding for easy V1 comparison."""
    data = (json.dumps(candidate_ids, ensure_ascii=False, indent=2, sort_keys=True) + "\n").encode("utf-8")
    return hashlib.sha256(data).hexdigest()


def annotate_preference(candidate: dict[str, Any]) -> dict[str, Any]:
    """Return actual matched topic/field/word evidence for a candidate."""
    cached = candidate.get("topic_preference")
    if isinstance(cached, dict) and cached.get("rule_version") == PREFERENCE_RULE_VERSION:
        return cached

    fields = {
        "path": str(candidate.get("path", "")),
        "name": str(candidate.get("name", "")),
        "statement": str(candidate.get("statement", "")),
        "declaration_header": str(candidate.get("declaration_header", "")),
    }
    topics: list[str] = []
    matches: list[dict[str, str]] = []
    for topic, patterns in PREFERRED_TOPICS.items():
        topic_matches: list[dict[str, str]] = []
        for field, text in fields.items():
            for pattern in patterns:
                match = re.search(pattern, text, re.IGNORECASE)
                if match:
                    evidence = {"field": field, "term": match.group(0)}
                    if evidence not in topic_matches:
                        topic_matches.append(evidence)
        if topic_matches:
            topics.append(topic)
            matches.extend({"topic": topic, **evidence} for evidence in topic_matches[:3])

    if matches:
        reasons = []
        for topic in topics:
            evidence = [
                f"{item['field']}:{item['term']}"
                for item in matches
                if item["topic"] == topic
            ]
            reasons.append(f"{topic} matched {', '.join(dict.fromkeys(evidence))}")
        reason = "; ".join(reasons)
    else:
        reason = "No configured preferred-topic keyword matched the source path, name, or statement."
    return {
        "rule_version": PREFERENCE_RULE_VERSION,
        "topics": topics,
        "matches": matches,
        "reason": reason,
    }


def _candidate_snapshot(candidate: dict[str, Any]) -> dict[str, Any]:
    return {
        "id": str(candidate["id"]),
        "source_ids": list(dict.fromkeys(str(x) for x in candidate.get("source_ids", [candidate["id"]]))),
        "name": str(candidate.get("name", candidate["id"])),
        "path": str(candidate.get("path", "")),
        "revision": str(candidate.get("revision", "")),
        "tier": str(candidate["tier"]),
        "score": candidate.get("score", 0),
        "preference": annotate_preference(candidate),
    }


def build_draw_receipt(
    eligible: list[dict[str, Any]], seed_text: str, round_no: int, snapshot_round: int
) -> dict[str, Any]:
    """Draw up to three candidates, prioritizing matched topics, then select one."""
    if not eligible:
        raise ValueError("eligible pool must not be empty")

    ordered = sorted(eligible, key=lambda candidate: str(candidate["id"]))
    snapshots = [_candidate_snapshot(candidate) for candidate in ordered]
    preferred = [
        (candidate, snapshot)
        for candidate, snapshot in zip(ordered, snapshots)
        if snapshot["preference"]["topics"]
    ]
    fallback = [
        (candidate, snapshot)
        for candidate, snapshot in zip(ordered, snapshots)
        if not snapshot["preference"]["topics"]
    ]
    shortlist_size = min(3, len(ordered))
    rng = random.Random(seed_text)

    preferred_count = min(shortlist_size, len(preferred))
    chosen_pairs = rng.sample(preferred, preferred_count) if preferred_count else []
    remaining = shortlist_size - len(chosen_pairs)
    if remaining:
        if preferred_count == 0:
            chosen_pairs = rng.sample(list(zip(ordered, snapshots)), shortlist_size)
        else:
            chosen_pairs.extend(rng.sample(fallback, remaining))
    shortlist = [snapshot for _, snapshot in chosen_pairs]
    selected_index = rng.randrange(len(shortlist))

    eligible_ids = [snapshot["id"] for snapshot in snapshots]
    preferred_snapshots = [snapshot for _, snapshot in preferred]
    shortlist_ids = [snapshot["id"] for snapshot in shortlist]
    if preferred:
        pool_reason = (
            f"{len(preferred)} of {len(ordered)} eligible T1/T2 candidates matched "
            f"{PREFERENCE_RULE_VERSION}; sampled {preferred_count} preferred candidate(s)"
        )
        if remaining:
            pool_reason += f" and filled {remaining} slot(s) from the remaining eligible candidates"
        else:
            pool_reason += ""
        pool_reason += "."
    else:
        pool_reason = (
            f"No eligible T1/T2 candidate matched {PREFERENCE_RULE_VERSION}; "
            f"sampled {shortlist_size} from the full eligible pool."
        )

    return {
        "draw_protocol": "gacha-draw-v1.1-three-candidates",
        "round": round_no,
        "snapshot_round": snapshot_round,
        "pool_size": len(ordered),
        "shortlist_sha256": _v1_compatible_id_digest(eligible_ids),
        "eligible_pool_sha256": _pool_digest(snapshots),
        "preferred_pool_size": len(preferred),
        "preferred_pool_sha256": _pool_digest(preferred_snapshots),
        "preference_rule_version": PREFERENCE_RULE_VERSION,
        "preference_reason": pool_reason,
        "seed_material": seed_text,
        "seed_sha256": hashlib.sha256(seed_text.encode("utf-8")).hexdigest(),
        "candidates": shortlist,
        "candidate_shortlist_sha256": hashlib.sha256(_canonical_bytes(shortlist)).hexdigest(),
        "selected_index": selected_index,
        "selected_id": shortlist[selected_index]["id"],
    }
