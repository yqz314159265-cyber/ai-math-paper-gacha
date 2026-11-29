#!/usr/bin/env python3
"""Exact family search for WOWII-133, using only Python's standard library.

No floats are used. Trees of order 8 are exhausted through their Prüfer codes;
other entries are named explicit graph families/examples. The induced-path
number is computed from vertex subsets for every non-tree graph; for trees it
equals diameter + 1 because every tree path is induced.
"""
from __future__ import annotations

from fractions import Fraction
from itertools import combinations, product
import json
from pathlib import Path


def adjacency(n: int, edges: list[tuple[int, int]]) -> list[int]:
    a = [0] * n
    for u, v in edges:
        a[u] |= 1 << v
        a[v] |= 1 << u
    return a


def distances(adj: list[int], src: int) -> list[int]:
    d = [-1] * len(adj)
    d[src] = 0
    queue = [src]
    for v in queue:
        todo = adj[v]
        while todo:
            bit = todo & -todo
            todo ^= bit
            w = bit.bit_length() - 1
            if d[w] < 0:
                d[w] = d[v] + 1
                queue.append(w)
    return d


def radius_diameter(adj: list[int]) -> tuple[int, int]:
    ecc = [max(distances(adj, v)) for v in range(len(adj))]
    return min(ecc), max(ecc)


def is_c4_free(adj: list[int]) -> bool:
    for u, v in combinations(range(len(adj)), 2):
        if (adj[u] & adj[v]).bit_count() >= 2:
            return False
    return True


def has_triangle(adj: list[int]) -> bool:
    for u in range(len(adj)):
        ns = adj[u]
        while ns:
            bit = ns & -ns
            ns ^= bit
            v = bit.bit_length() - 1
            if adj[v] & (adj[u] & ~((1 << (v + 1)) - 1)):
                return True
    return False


def independent_number(adj: list[int], vertices: int) -> int:
    best = 0
    s = vertices
    while True:
        if s.bit_count() > best:
            t, independent = s, True
            while t:
                bit = t & -t
                t ^= bit
                v = bit.bit_length() - 1
                if adj[v] & (s ^ bit):
                    independent = False
                    break
            if independent:
                best = s.bit_count()
        if not s:
            return best
        s = (s - 1) & vertices


def local_alpha(adj: list[int]) -> list[int]:
    return [independent_number(adj, ns) for ns in adj]


def is_induced_path(adj: list[int], vertices: int) -> bool:
    k = vertices.bit_count()
    if k == 1:
        return True
    edge_count = 0
    for v in range(len(adj)):
        if (vertices >> v) & 1:
            edge_count += (adj[v] & vertices).bit_count()
            if (adj[v] & vertices).bit_count() > 2:
                return False
    if edge_count != 2 * (k - 1):
        return False
    start = (vertices & -vertices).bit_length() - 1
    seen = 1 << start
    stack = [start]
    while stack:
        v = stack.pop()
        todo = adj[v] & vertices & ~seen
        while todo:
            bit = todo & -todo
            todo ^= bit
            seen |= bit
            stack.append(bit.bit_length() - 1)
    return seen == vertices


def path_number(adj: list[int]) -> int:
    n = len(adj)
    for k in range(n, 0, -1):
        for tup in combinations(range(n), k):
            mask = sum(1 << v for v in tup)
            if is_induced_path(adj, mask):
                return k
    raise AssertionError("singleton should always be an induced path")


def analyze(name: str, n: int, edges: list[tuple[int, int]], *, tree=False) -> dict:
    adj = adjacency(n, edges)
    rad, diam = radius_diameter(adj)
    loc = local_alpha(adj)
    pth = diam + 1 if tree else path_number(adj)
    total = sum(loc)
    avg = Fraction(total, n)
    formal_margin = Fraction(pth - rad) - avg
    return {
        "name": name,
        "n": n,
        "edges": [list(e) for e in edges],
        "connected": all(d >= 0 for d in distances(adj, 0)),
        "C4_free": is_c4_free(adj),
        "has_triangle": has_triangle(adj),
        "regular_degrees": sorted({x.bit_count() for x in adj}),
        "radius": rad,
        "diameter": diam,
        "local_alpha": loc,
        "local_alpha_sum": total,
        "average_local_alpha": str(avg),
        "path_number": pth,
        "formal_margin_path_minus_radius_minus_average": str(formal_margin),
    }


def prufer_tree(seq: tuple[int, ...], n: int) -> list[tuple[int, int]]:
    degree = [1] * n
    for x in seq:
        degree[x] += 1
    edges = []
    for x in seq:
        leaf = next(i for i, d in enumerate(degree) if d == 1)
        edges.append((leaf, x))
        degree[leaf] -= 1
        degree[x] -= 1
    leaves = [i for i, d in enumerate(degree) if d == 1]
    edges.append((leaves[0], leaves[1]))
    return edges


def family_edges() -> list[tuple[str, int, list[tuple[int, int]], bool]]:
    out = []
    # Friendship graphs: m triangles sharing one center.
    for m in range(4, 9):
        edges = []
        for i in range(m):
            a, b = 1 + 2 * i, 2 + 2 * i
            edges += [(0, a), (0, b), (a, b)]
        out.append((f"friendship_F{m}", 2 * m + 1, edges, False))
    # A chain of triangles, consecutive blocks sharing one articulation vertex.
    for m in range(4, 8):
        edges = []
        for i in range(m):
            a, b, c = i, i + 1, m + i + 1
            edges += [(a, b), (a, c), (b, c)]
        out.append((f"triangle_cactus_chain_{m}", 2 * m + 1, edges, False))
    # Standard tree shapes. All paths in a tree are induced.
    for n in range(8, 17):
        out.append((f"star_{n}", n, [(0, i) for i in range(1, n)], True))
        out.append((f"path_tree_{n}", n, [(i, i + 1) for i in range(n - 1)], True))
        # Broom: a path of length 3 with remaining leaves attached at one end.
        broom = [(i, i + 1) for i in range(3)] + [(2, i) for i in range(4, n)]
        out.append((f"broom_{n}", n, broom, True))
        # Double-star with as balanced a split of leaves as possible.
        left = (n - 2) // 2
        right = n - 2 - left
        ds = [(0, 1)] + [(0, 2 + i) for i in range(left)]
        ds += [(1, 2 + left + i) for i in range(right)]
        out.append((f"double_star_{n}", n, ds, True))
    # Petersen graph (cubic, girth five) and expansion of vertex 0 to a triangle.
    petersen = [(i, (i + 1) % 5) for i in range(5)]
    petersen += [(i, 5 + i) for i in range(5)]
    petersen += [(5 + i, 5 + ((i + 2) % 5)) for i in range(5)]
    out.append(("Petersen_cubic", 10, petersen, False))
    # Heawood graph as the incidence graph of the Fano plane (points are
    # nonzero vectors of F_2^3; lines are 2D subspaces).
    lines = set()
    for x in range(1, 8):
        for y in range(x + 1, 8):
            z = x ^ y
            lines.add(tuple(sorted((x - 1, y - 1, z - 1))))
    fano_lines = sorted(lines)
    heawood = [(point, 7 + j) for j, line in enumerate(fano_lines) for point in line]
    out.append(("Heawood_cubic_Fano_incidence", 14, heawood, False))
    # Remove vertex 0, relabel the other nine vertices 0..8, then replace it
    # by a triangle attached to its former neighbors 1,4,5.
    expanded = [(min(u, v) - 1, max(u, v) - 1)
                for u, v in petersen if 0 not in (u, v)]
    expanded += [(9, 10), (10, 11), (11, 9)]
    expanded += [(9, 0), (10, 3), (11, 4)]
    out.append(("Petersen_vertex_to_triangle_cubic", 12, expanded, False))
    return out


def main() -> None:
    results = []
    # Exhaust all labeled trees of order 8 via Prüfer sequences. This is an
    # exact exhaustive check; duplicate isomorphism types do not affect minima.
    tree_best = None
    tree_count = 0
    for seq in product(range(8), repeat=6):
        edges = prufer_tree(seq, 8)
        r = analyze("tree_n8", 8, edges, tree=True)
        tree_count += 1
        margin = Fraction(r["formal_margin_path_minus_radius_minus_average"])
        if tree_best is None or margin < Fraction(tree_best["formal_margin_path_minus_radius_minus_average"]):
            tree_best = r
    assert tree_count == 8**6
    results.append({"family": "all_labeled_trees_n8_via_Prufer", "count": tree_count,
                    "minimum": tree_best})

    for name, n, edges, tree in family_edges():
        r = analyze(name, n, edges, tree=tree)
        if not r["connected"]:
            raise AssertionError(f"unexpected disconnected family member: {name}")
        results.append(r)

    ordered = sorted(
        (r for r in results if "formal_margin_path_minus_radius_minus_average" in r),
        key=lambda r: Fraction(r["formal_margin_path_minus_radius_minus_average"]),
    )
    report = {
        "method": "exact Python integers and fractions; no floats",
        "induced_path_method": "subset definition for named non-trees; diameter+1 for trees",
        "all_labeled_order_8_trees_checked": tree_count,
        "sampled_family_count_including_tree_minimum_record": len(results),
        "negative_formal_margin_count": sum(
            Fraction(r["formal_margin_path_minus_radius_minus_average"]) < 0 for r in ordered
        ),
        "minimum_candidates": ordered[:12],
        "all_results": results,
    }
    out = Path(__file__).with_name("family_search_results.json")
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(f"Exhausted {tree_count} labeled trees on n=8 by Prüfer codes.")
    print(f"Analyzed {len(results)-1} named non-tree/tree family instances.")
    print(f"Negative formal margins: {report['negative_formal_margin_count']}")
    for r in ordered[:12]:
        print(f"{r['name']}: n={r['n']} rad={r['radius']} diam={r['diameter']} "
              f"local={r['local_alpha']} avg={r['average_local_alpha']} "
              f"path={r['path_number']} margin={r['formal_margin_path_minus_radius_minus_average']} "
              f"C4free={r['C4_free']} triangle={r['has_triangle']} edges={r['edges']}")
    print(f"JSON: {out}")


if __name__ == "__main__":
    main()
