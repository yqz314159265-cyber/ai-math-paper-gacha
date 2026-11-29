import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
Small reusable pieces for the geodesic lower bound on the path number.

The graph-specific `isInducedPath` and `path` definitions used by the WOWII
formal statement live in FormalConjecturesForMathlib. This file deliberately
imports only Mathlib and isolates the metric fact needed to rule out a chord.
-/

namespace WOW133Sprint

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A subwalk of a geodesic is itself distance-minimizing. -/
theorem geodesic_subwalk_length_eq_dist {u v a b : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (q : G.Walk a b) (hq : q.IsSubwalk p) :
    q.length = G.dist a b :=
  SimpleGraph.length_eq_dist_of_subwalk hp hq

/-- A chord joining the endpoints of a geodesic subwalk forces its index gap
to be at most one. In applications the subwalk has length `j - i`. -/
theorem geodesic_subwalk_adj_endpoint_gap {u v a b : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    (q : G.Walk a b) (hq : q.IsSubwalk p)
    {i j : ℕ} (hgap : q.length = j - i)
    (hadj : G.Adj a b) : j ≤ i + 1 := by
  have hmin := geodesic_subwalk_length_eq_dist p hp q hq
  rw [hgap, SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at hmin
  omega

/-- On a distance-minimizing walk, a chord between vertices at indices `i` and
`j` forces the indices to be consecutive. -/
theorem geodesic_walk_adjacent_indices {u v : V}
    (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length)
    (hadj : G.Adj (p.getVert i) (p.getVert j)) : j ≤ i + 1 := by
  let q := (p.drop i).take (j - i)
  have hi : i ≤ j := Nat.le_of_lt hij
  have hqLen : q.length = j - i := by
    dsimp [q]
    rw [Walk.take_length, Walk.drop_length]
    rw [Nat.min_eq_left (by omega : j - i ≤ p.length - i)]
  have hqSub : q.IsSubwalk p := by
    dsimp [q]
    exact SimpleGraph.Walk.IsSubwalk.trans
      ((p.drop i).isSubwalk_take (j - i)) (p.isSubwalk_drop i)
  apply geodesic_subwalk_adj_endpoint_gap p hp q hqSub hqLen
  simpa [Walk.drop_getVert, Nat.add_sub_of_le hi] using hadj

end WOW133Sprint
