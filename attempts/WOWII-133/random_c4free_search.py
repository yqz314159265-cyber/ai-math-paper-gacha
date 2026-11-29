#!/usr/bin/env python3
"""Deterministic exact-metric search among random C4-free connected graphs.

Candidates start from a random labeled tree and receive random extra edges only
when the edge preserves C4-freeness. All reported metrics are exact; this is a
targeted search, not an exhaustive graph census.
"""
from __future__ import annotations

from fractions import Fraction
import json
import random
from pathlib import Path

from search_families import adjacency, analyze, has_triangle, is_c4_free, prufer_tree


def random_candidate(rng: random.Random, n: int, target_extra: int):
    seq = tuple(rng.randrange(n) for _ in range(n - 2))
    edges = prufer_tree(seq, n)
    aset = {tuple(sorted(e)) for e in edges}
    a = adjacency(n, edges)
    candidates = [(u, v) for u in range(n) for v in range(u + 1, n) if (u, v) not in aset]
    rng.shuffle(candidates)
    added = 0
    # First prefer closing triangles, then sample remaining possible chords.
    candidates.sort(key=lambda e: 0 if a[e[0]] & a[e[1]] else 1)
    # Randomize among equal priority classes after sorting.
    i = 0
    while i < len(candidates):
        j = i + 1
        while j < len(candidates) and bool(a[candidates[j][0]] & a[candidates[j][1]]) == bool(
            a[candidates[i][0]] & a[candidates[i][1]]
        ):
            j += 1
        chunk = candidates[i:j]
        rng.shuffle(chunk)
        candidates[i:j] = chunk
        i = j
    for u, v in candidates:
        if added >= target_extra:
            break
        a[u] |= 1 << v
        a[v] |= 1 << u
        if is_c4_free(a):
            aset.add((u, v))
            added += 1
        else:
            a[u] ^= 1 << v
            a[v] ^= 1 << u
    return sorted(aset), added


def main() -> None:
    rng = random.Random(133_2026)
    quota = {8: 900, 9: 700, 10: 500, 11: 350, 12: 250, 14: 100}
    best_by_order = {}
    c4free_triangle_candidates = 0
    negatives = []
    for n, count in quota.items():
        best = None
        triangle_count = 0
        for k in range(count):
            edges, _ = random_candidate(rng, n, rng.randrange(1, max(2, n // 2 + 1)))
            a = adjacency(n, edges)
            if not is_c4_free(a):
                raise AssertionError("edge acceptance violated C4-free invariant")
            tri = has_triangle(a)
            if not tri:
                continue
            c4free_triangle_candidates += 1
            triangle_count += 1
            r = analyze(f"random_c4free_triangle_n{n}_{k}", n, edges)
            margin = Fraction(r["formal_margin_path_minus_radius_minus_average"])
            if best is None or margin < Fraction(best["formal_margin_path_minus_radius_minus_average"]):
                best = r
            if margin < 0:
                negatives.append(r)
        best_by_order[n] = {"sampled": count, "triangle_graphs_analyzed": triangle_count,
                            "minimum": best}
    result = {
        "seed": 1332026,
        "search": "random Prüfer tree plus random C4-preserving edge additions",
        "draws_by_order": quota,
        "C4_free_triangle_draws_analyzed": c4free_triangle_candidates,
        "negative_formal_margin_count": len(negatives),
        "negative_witnesses": negatives,
        "minimum_by_order": best_by_order,
        "metric_arithmetic": "integers and fractions only; no floats",
    }
    out = Path(__file__).with_name("random_search_results.json")
    out.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(f"C4-free connected triangle graphs analyzed: {c4free_triangle_candidates}")
    print(f"negative formal margins: {len(negatives)}")
    for n, item in best_by_order.items():
        r = item["minimum"]
        if r:
            print(f"n={n} min={r['formal_margin_path_minus_radius_minus_average']} "
                  f"rad={r['radius']} diam={r['diameter']} avg={r['average_local_alpha']} "
                  f"path={r['path_number']} local={r['local_alpha']} edges={r['edges']}")
    print(f"JSON: {out}")


if __name__ == "__main__":
    main()
