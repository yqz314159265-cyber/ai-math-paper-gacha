#!/usr/bin/env python3
"""Exact small-graph screen for WOWII Graph Conjecture 133.

Exhausts every labeled simple graph on 2--7 vertices. Metrics are computed
with integer bit masks and Fraction arithmetic; no graph package is used.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations
import json


def graph_data(n: int):
    edges = list(combinations(range(n), 2))
    edge_bit = {(u, v): 1 << i for i, (u, v) in enumerate(edges)}
    subsets = list(range(1, 1 << n))
    subsets.sort(key=int.bit_count, reverse=True)
    induced_edge_mask = {}
    for s in subsets:
        m = 0
        for i, (u, v) in enumerate(edges):
            if (s >> u) & 1 and (s >> v) & 1:
                m |= 1 << i
        induced_edge_mask[s] = m
    return edges, edge_bit, subsets, induced_edge_mask


def adjacency_from_mask(n: int, edges, mask: int) -> list[int]:
    adj = [0] * n
    for i, (u, v) in enumerate(edges):
        if (mask >> i) & 1:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
    return adj


def connected(adj: list[int]) -> bool:
    seen = 1
    todo = [0]
    while todo:
        v = todo.pop()
        new = adj[v] & ~seen
        while new:
            bit = new & -new
            new -= bit
            seen |= bit
            todo.append(bit.bit_length() - 1)
    return seen == (1 << len(adj)) - 1


def distances(adj: list[int], source: int) -> list[int]:
    d = [-1] * len(adj)
    d[source] = 0
    todo = [source]
    for v in todo:
        new = adj[v]
        while new:
            bit = new & -new
            new -= bit
            w = bit.bit_length() - 1
            if d[w] < 0:
                d[w] = d[v] + 1
                todo.append(w)
    return d


def radius(adj: list[int]) -> int:
    return min(max(distances(adj, v)) for v in range(len(adj)))


def has_c4(adj: list[int]) -> bool:
    n = len(adj)
    # Any two distinct common neighbours of a vertex pair give a 4-cycle.
    for u, v in combinations(range(n), 2):
        if (adj[u] & adj[v]).bit_count() >= 2:
            return True
    return False


def indep_number_on_mask(adj: list[int], vertices: int) -> int:
    best = 0
    sub = vertices
    while True:
        if sub.bit_count() > best:
            independent = True
            todo = sub
            while todo:
                bit = todo & -todo
                todo -= bit
                v = bit.bit_length() - 1
                if adj[v] & (sub ^ bit):
                    independent = False
                    break
            if independent:
                best = sub.bit_count()
        if sub == 0:
            break
        sub = (sub - 1) & vertices
    return best


def local_independence(adj: list[int]) -> list[int]:
    return [indep_number_on_mask(adj, adj[v]) for v in range(len(adj))]


def is_induced_path(adj: list[int], vertices: int, edge_count: int) -> bool:
    k = vertices.bit_count()
    if edge_count != k - 1:
        return False
    todo = vertices
    start = (vertices & -vertices).bit_length() - 1
    seen = 1 << start
    stack = [start]
    while stack:
        v = stack.pop()
        ns = adj[v] & vertices
        if ns.bit_count() > 2:
            return False
        new = ns & ~seen
        while new:
            bit = new & -new
            new -= bit
            seen |= bit
            stack.append(bit.bit_length() - 1)
    return seen == vertices


def path_number(adj: list[int], subsets: list[int], induced_edge_mask: dict[int, int], mask: int) -> int:
    for s in subsets:
        if is_induced_path(adj, s, (mask & induced_edge_mask[s]).bit_count()):
            return s.bit_count()
    return 1


def describe(n: int, edges, mask: int) -> str:
    return ",".join(f"{u}-{v}" for i, (u, v) in enumerate(edges) if (mask >> i) & 1)


def run_order(n: int) -> dict[str, object]:
    edges, _, subsets, induced_edge_mask = graph_data(n)
    total_masks = 1 << len(edges)
    connected_count = c4free_count = 0
    formal_violations = []
    source_violations = []
    stronger_formal_count = 0
    max_formal_source_gap = Fraction(0)
    max_gap_graph = None
    min_stronger_formal_margin = None
    min_formal_margin = None
    min_source_margin = None
    min_formal_graph = min_source_graph = None

    for mask in range(total_masks):
        adj = adjacency_from_mask(n, edges, mask)
        if not connected(adj):
            continue
        connected_count += 1
        c4 = has_c4(adj)
        if not c4:
            c4free_count += 1
        rad = radius(adj)
        pth = path_number(adj, subsets, induced_edge_mask, mask)
        local = local_independence(adj)
        avg = Fraction(sum(local), n)
        exponent = 0 if c4 else 1
        formal_rhs = Fraction(rad) + (avg ** exponent)
        source_rhs = Fraction(rad) + (Fraction(avg.numerator // avg.denominator) if not c4 else 0)
        formal_margin = Fraction(pth) - formal_rhs
        source_margin = Fraction(pth) - source_rhs
        if formal_rhs > source_rhs:
            stronger_formal_count += 1
            gap = formal_rhs - source_rhs
            if gap > max_formal_source_gap:
                max_formal_source_gap, max_gap_graph = gap, mask
            if min_stronger_formal_margin is None or formal_margin < min_stronger_formal_margin:
                min_stronger_formal_margin = formal_margin
        if min_formal_margin is None or formal_margin < min_formal_margin:
            min_formal_margin, min_formal_graph = formal_margin, mask
        if min_source_margin is None or source_margin < min_source_margin:
            min_source_margin, min_source_graph = source_margin, mask
        if formal_margin < 0:
            formal_violations.append((mask, rad, avg, pth, c4, local, formal_margin))
        if source_margin < 0:
            source_violations.append((mask, rad, avg, pth, c4, local, source_margin))

    return {
        "n": n,
        "graphs": total_masks,
        "connected": connected_count,
        "C4_free_connected": c4free_count,
        "formal_violations": formal_violations,
        "source_violations": source_violations,
        "stronger_formal_count": stronger_formal_count,
        "max_formal_source_gap": max_formal_source_gap,
        "max_gap_graph": max_gap_graph,
        "min_stronger_formal_margin": min_stronger_formal_margin,
        "min_formal_margin": min_formal_margin,
        "min_formal_graph": min_formal_graph,
        "min_source_margin": min_source_margin,
        "min_source_graph": min_source_graph,
        "edges": edges,
    }


def main() -> None:
    per_order = []
    for n in range(2, 8):
        r = run_order(n)
        per_order.append({
            "n": n,
            "labeled_graphs": r["graphs"],
            "connected_graphs": r["connected"],
            "connected_C4_free_graphs": r["C4_free_connected"],
            "formal_counterexamples": len(r["formal_violations"]),
            "source_bracket_counterexamples": len(r["source_violations"]),
            "formal_minimum_margin": str(r["min_formal_margin"]),
            "source_bracket_minimum_margin": str(r["min_source_margin"]),
            "formal_minimum_margin_edges": describe(n, r["edges"], r["min_formal_graph"]),
            "source_bracket_minimum_margin_edges": describe(n, r["edges"], r["min_source_graph"]),
            "formal_rhs_strictly_stronger_graphs": r["stronger_formal_count"],
            "max_formal_source_gap": str(r["max_formal_source_gap"]),
            "max_gap_edges": (describe(n, r["edges"], r["max_gap_graph"])
                              if r["max_gap_graph"] is not None else None),
        })
        print(f"n={n}: labeled={r['graphs']}, connected={r['connected']}, "
              f"C4-free-connected={r['C4_free_connected']}")
        print(f"  formal violations={len(r['formal_violations'])}; "
              f"minimum margin={r['min_formal_margin']}")
        print(f"  floor/indicator violations={len(r['source_violations'])}; "
              f"minimum margin={r['min_source_margin']}")
        print(f"  formal RHS strictly stronger on {r['stronger_formal_count']} graphs; "
              f"max difference={r['max_formal_source_gap']}; "
              f"min formal margin among these={r['min_stronger_formal_margin']}")
        if r["formal_violations"]:
            m, rad, avg, pth, c4, local, margin = r["formal_violations"][0]
            print(f"  first formal counterexample: edges={describe(n, r['edges'], m)} "
                  f"rad={rad}, local={local}, avg={avg}, C4={c4}, path={pth}, "
                  f"formal margin={margin}")
        if r["source_violations"]:
            m, rad, avg, pth, c4, local, margin = r["source_violations"][0]
            print(f"  first source counterexample: edges={describe(n, r['edges'], m)} "
                  f"rad={rad}, local={local}, avg={avg}, C4={c4}, path={pth}, "
                  f"source margin={margin}")
        if n >= 6:
            for label, mask_key in (("formal", "min_formal_graph"), ("source", "min_source_graph")):
                mask = r[mask_key]
                adj = adjacency_from_mask(n, r["edges"], mask)
                print(f"  min-{label} witness edges={describe(n, r['edges'], mask)} "
                      f"deg={[a.bit_count() for a in adj]}, "
                      f"local={local_independence(adj)}")
    with open("attempts/WOWII-133/enumeration_by_order.json", "w", encoding="utf-8") as f:
        json.dump({"orders": per_order}, f, indent=2)
        f.write("\n")


if __name__ == "__main__":
    main()
