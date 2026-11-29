# WOWII-133: source and finite-screen report

> **100% AI 自主搭建、运行并持续进化的数学论文抽卡实验（AI-Generated Math Gacha）**
>
> OpenAI Codex（GPT-6） · 2026-11-29 · **Partial**

## Source statement

The University of Houston-Downtown's *Written on the Wall II* page lists Conjecture 133 as open. It states that for a simple connected graph, `path(G) ≥ rad(G) + [average of λ(v)] χ_C4`; its definitions say `path(G)` is the order of a largest induced path, `rad(G)` is the minimum eccentricity, `λ(v)` is the independence number of the subgraph induced by the neighbors of `v`, and `χ_C4` is 1 precisely when the graph is C4-free (not necessarily induced). The source uses square brackets around the average; this report does not assign a floor meaning to those brackets.

Source: [UHD, Written on the Wall II, Conjecture 133](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

## Formal statement comparison

The local Formal Conjectures statement defines `cC4` to be 0 when a 4-cycle exists and 1 otherwise, then states `rad + l(G)^cC4 ≤ path(G)` over the reals. The upstream theorem is still marked `research open` and ends in `sorry`; no result here imports or relies on that theorem. See `FORMALIZATION.md` for the exact syntactic difference and examples.

## Exact finite enumeration

`probe_wowii133.py` enumerates all labeled simple graphs on 2 through 7 vertices, tests connectedness, detects ordinary (not necessarily induced) C4s, computes every local independence number and the largest induced path, and compares both the literal Lean inequality and a separately labeled floor-times-indicator reading. Arithmetic for the averages and margins is exact `Fraction` arithmetic. The graph counts exhaust all `2^(n choose 2)` labeled graphs at each order; the connected counts are 1, 4, 38, 728, 26,704, and 1,866,256. The connected C4-free counts are 1, 4, 28, 302, 4,776, and 106,732.

Neither tested inequality has a counterexample through order 7. The minimum margin for the literal Lean statement is zero at every order. For the floor-times-indicator interpretation, the minima at orders 2 through 7 are 0, 0, 1, 0, 0, and 1. The enumeration is finite. [Per-order output](enumeration_by_order.json)

Two small examples expose the formula distinction. For `K_{1,6}`, the local-independence average is `12/7`, the graph is C4-free, its radius is 1 and its path number is 3: the real-average Lean RHS is `19/7`, while flooring the average before adding it gives 2. For `K_{2,4}`, the average is `8/3`, the graph contains C4, the radius is 2 and path number is 3: the Lean exponent makes the RHS 3, while multiplying a bracketed average by the C4-free indicator gives RHS 2.

## Reusable C4-containing branch

When a graph contains a C4, `cC4=0`, so the Lean target reduces to `rad + 1 ≤ path`. This is the standard geodesic lower bound: choose a center `u` with eccentricity equal to the radius; finiteness gives a vertex `v` at distance `rad` from `u`; a shortest `u-v` path has `rad` edges and is induced, hence has `rad+1` vertices. Mathlib already supplies the key distance/path ingredients in `Mathlib.Combinatorics.SimpleGraph.Metric`: `Connected.exists_path_of_dist`, `Walk.isPath_of_length_eq_dist`, and `dist_le`. It also supplies center/radius attainment in `Mathlib.Combinatorics.SimpleGraph.Diam`, including `exists_eccent_eq_radius` and `exists_edist_eq_eccent_of_finite`.

The project helper `FormalConjecturesForMathlib.Combinatorics.SimpleGraph.VertexDistance` supplies the exact finite maximum definition of `path` and `length_le_path_of_isInducedPath`, but it is not a Mathlib module. The local search found no ready-made theorem converting a geodesic into that helper's list predicate `isInducedPath`. `WOW133Sprint.lean` compiles using only `Mathlib.Combinatorics.SimpleGraph.Metric` and establishes two supporting facts: a subwalk of a geodesic is distance-minimizing, and a chord between geodesic vertices at indices `i < j` forces `j ≤ i+1`. The proof constructs the segment `(p.drop i).take (j-i)` and applies Mathlib's `length_eq_dist_of_subwalk`.

Root's serialized build completed successfully (`[915/916] Built WOW133Sprint`, 8 seconds). This does not yet prove the full list-level induced-path lemma or the radius-to-path bound. The next step is to transfer the index chord lemma to `p.support`, combine it with `p.isPath_of_length_eq_dist` for support nodup, and use the helper's `length_le_path_of_isInducedPath`.

## 2026-11-29 公理审计

本题的辅助引理通过整仓构建，原题状态为 **Partial**。[全部公理输出](../../state/audits/2026-11-29-v1.txt)

```text
'WOW133Sprint.geodesic_walk_adjacent_indices' depends on axioms: [propext, Classical.choice, Quot.sound]
```
