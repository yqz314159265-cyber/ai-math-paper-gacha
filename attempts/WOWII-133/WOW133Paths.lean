import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import WOW133Sprint

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Check if a list of vertices forms an induced path in `G`.
Copied from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean. -/
def isInducedPath (G : SimpleGraph α) (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j : Fin l.length,
    G.Adj (l.get i) (l.get j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- The number of vertices in a largest induced path of the graph.
Copied from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean. -/
noncomputable def path (G : SimpleGraph α) : ℕ :=
  open scoped Classical in
  let induced_paths := Finset.univ.filter (fun s : Finset α =>
    ∃ l : List α, l.toFinset = s ∧ isInducedPath G l)
  (induced_paths.image Finset.card).max.getD 0

/-- An explicit induced path witnesses a lower bound for `path`.
Copied from FormalConjecturesForMathlib/Combinatorics/SimpleGraph/VertexDistance.lean. -/
theorem length_le_path_of_isInducedPath (G : SimpleGraph α) (l : List α)
    (hl : G.isInducedPath l) : l.length ≤ path G := by
  classical
  unfold path
  let inducedPaths := Finset.univ.filter (fun s : Finset α ↦
    ∃ vertices : List α, vertices.toFinset = s ∧ G.isInducedPath vertices)
  have hmem : l.toFinset ∈ inducedPaths := by
    simp [inducedPaths]
    exact ⟨l, rfl, hl⟩
  have hcard : l.toFinset.card ∈ inducedPaths.image Finset.card :=
    Finset.mem_image.mpr ⟨l.toFinset, hmem, rfl⟩
  change l.length ≤ (inducedPaths.image Finset.card).max.getD 0
  rw [← List.toFinset_card_of_nodup hl.1]
  have hle := Finset.le_max hcard
  cases hmaximum : (inducedPaths.image Finset.card).max with
  | bot => simp [hmaximum] at hle
  | coe maximum =>
      rw [hmaximum] at hle
      have hleNat : l.toFinset.card ≤ maximum := WithBot.coe_le_coe.mp hle
      simpa [hmaximum, Option.getD] using hleNat

/-- Independence number of the neighbourhood of `v`. -/
noncomputable def indepNeighborsCard (G : SimpleGraph α) (v : α) : ℕ :=
  (G.induce (G.neighborSet v)).indepNum

/-- The same quantity as a real number. -/
noncomputable def indepNeighbors (G : SimpleGraph α) (v : α) : ℝ :=
  (indepNeighborsCard G v : ℝ)

/-- Average of `indepNeighbors` over all vertices. -/
noncomputable def averageIndepNeighbors (G : SimpleGraph α) : ℝ :=
  (∑ v ∈ Finset.univ, indepNeighbors G v) / (Fintype.card α : ℝ)

/-- Abbreviation for the average independence number of the neighborhoods.
-/
noncomputable abbrev l (G : SimpleGraph α) : ℝ := averageIndepNeighbors G

end SimpleGraph

namespace WOW133Sprint

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
/-- The support list of a shortest walk satisfies the project's induced-path
predicate. Chords are excluded by comparing the intervening subwalk with the
one-edge shortcut. -/
theorem geodesic_support_isInducedPath {u v : V} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : G.isInducedPath p.support := by
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  constructor
  · exact hpath.support_nodup
  · intro i j
    have hi : i.val ≤ p.length := by
      have hiLT : i.val < p.length + 1 := by
        simpa [Walk.length_support] using i.isLt
      omega
    have hj : j.val ≤ p.length := by
      have hjLT : j.val < p.length + 1 := by
        simpa [Walk.length_support] using j.isLt
      omega
    have hgeti : p.support.get i = p.getVert i.val := by
      simpa only [List.get_eq_getElem] using
        (p.getVert_eq_support_getElem hi).symm
    have hgetj : p.support.get j = p.getVert j.val := by
      simpa only [List.get_eq_getElem] using
        (p.getVert_eq_support_getElem hj).symm
    change G.Adj (p.support.get i) (p.support.get j) ↔
      i.val + 1 = j.val ∨ j.val + 1 = i.val
    constructor
    · intro hadj
      have hadj' : G.Adj (p.getVert i.val) (p.getVert j.val) := by
        simpa only [← hgeti, ← hgetj] using hadj
      rcases lt_trichotomy i.val j.val with hij | heq | hji
      · left
        have hgap := WOW133Sprint.geodesic_walk_adjacent_indices p hp hij hj hadj'
        omega
      · exfalso
        have hEq : p.getVert i.val = p.getVert j.val := congrArg p.getVert heq
        rw [hEq] at hadj'
        exact G.irrefl hadj'
      · right
        have hgap := WOW133Sprint.geodesic_walk_adjacent_indices p hp hji hi hadj'.symm
        omega
    · rintro (hij | hji)
      · have hadj := p.adj_getVert_succ (i := i.val) (by omega)
        simpa only [hgeti, hgetj, hij] using hadj
      · have hadj := p.adj_getVert_succ (i := j.val) (by omega)
        simpa only [hgeti, hgetj, hji] using hadj.symm

/-- A geodesic between any chosen endpoints gives an induced path. -/
theorem dist_succ_le_path (G : SimpleGraph V) (hconn : G.Connected) (u v : V) :
    G.dist u v + 1 ≤ G.path := by
  obtain ⟨p, _, hp⟩ := hconn.exists_path_of_dist u v
  have hle := G.length_le_path_of_isInducedPath p.support (geodesic_support_isInducedPath p hp)
  simpa [p.length_support, hp] using hle

theorem radius_succ_le_path [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) : G.radius.toNat + 1 ≤ G.path := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_radius_of_finite
  simpa [SimpleGraph.dist, huv] using dist_succ_le_path G hconn u v

theorem diameter_succ_le_path [Nonempty V] (G : SimpleGraph V)
    (hconn : G.Connected) : G.ediam.toNat + 1 ≤ G.path := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  simpa [SimpleGraph.dist, huv] using dist_succ_le_path G hconn u v

/-- The cycle predicate in the pinned target allows chords. -/
def HasFourCycle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

open scoped Classical in
theorem target_of_four_cycle [Nontrivial V] (G : SimpleGraph V)
    (hconn : G.Connected) (hc : HasFourCycle G) :
    (G.radius.toNat : ℝ) + SimpleGraph.l G ^ (if HasFourCycle G then 0 else 1 : ℕ) ≤
      (G.path : ℝ) := by
  rw [if_pos hc, pow_zero]
  exact_mod_cast radius_succ_le_path G hconn

omit [Fintype V] [DecidableEq V] in
theorem no_two_neighbors_inside_neighborhood {v x y z : V} (hc : ¬ HasFourCycle G)
    (hvy : G.Adj v y) (hvx : G.Adj v x) (hvz : G.Adj v z)
    (hxy : G.Adj x y) (hxz : G.Adj x z) : y = z := by
  by_contra hyz
  exact hc ⟨v, y, x, z, hvy.ne, hvx.ne, hvz.ne, hxy.ne.symm, hyz, hxz.ne,
    hvy, hxy.symm, hxz, hvz.symm⟩

end WOW133Sprint
