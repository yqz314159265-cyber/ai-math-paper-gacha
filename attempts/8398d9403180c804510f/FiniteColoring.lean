import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Logic.Equiv.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
Finite, exact counting lemmas for a random finite coloring argument.

No probability or real analysis is used.  The first theorem turns a strict
sum-of-bad-counts bound into one coloring outside every bad family.  The next
lemmas record the exact fixed-coordinate count and the subset witness needed
for the high-occupancy event.
-/

namespace Green68FiniteColoring

/-- If the sum of the sizes of finitely many bad sets is smaller than the
sample space, there is a sample outside every bad set. -/
theorem exists_avoiding_bad_sets {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    [DecidableEq Ω] (bad : ι → Finset Ω)
    (hbad : (∑ i : ι, (bad i).card) < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i : ι, ω ∉ bad i := by
  classical
  by_contra h
  push Not at h
  let U : Finset Ω := Finset.univ.biUnion bad
  have hsub : Finset.univ ⊆ U := by
    intro ω hω
    rcases h ω with ⟨i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hi⟩
  have hcard : Fintype.card Ω ≤ U.card := by
    simpa [U] using Finset.card_le_card hsub
  have hunion : U.card ≤ ∑ i : ι, (bad i).card := by
    simpa [U] using (Finset.card_biUnion_le (s := Finset.univ) (t := bad))
  omega

/-- Uniform per-event estimates can be summed without passing to a measure. -/
theorem exists_avoiding_bad_sets_of_uniform_bound {Ω ι : Type*}
    [Fintype Ω] [Fintype ι] [DecidableEq Ω] (bad : ι → Finset Ω) (b : ℕ)
    (hcount : ∀ i, (bad i).card ≤ b)
    (hsmall : Fintype.card ι * b < Fintype.card Ω) :
    ∃ ω : Ω, ∀ i : ι, ω ∉ bad i := by
  apply exists_avoiding_bad_sets bad
  calc
    (∑ i : ι, (bad i).card) ≤ ∑ _i : ι, b := by
      exact Finset.sum_le_sum fun i _ => hcount i
    _ = Fintype.card ι * b := by simp
    _ < Fintype.card Ω := hsmall

/-- A coloring has at least `t` zero-colored points in `S` only if some
`t`-element subset of `S` is entirely zero-colored. -/
theorem exists_zero_subset_of_card_zeroSet {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (f : α → β) (t : ℕ) (z : β)
    (hcount : t ≤ (S.filter fun x => f x = z).card) :
    ∃ T ∈ S.powersetCard t, ∀ x ∈ T, f x = z := by
  classical
  obtain ⟨T, hTS, hTc⟩ := Finset.exists_subset_card_eq hcount
  have hT : T ∈ S.powersetCard t := by
    exact Finset.mem_powersetCard.mpr ⟨hTS.trans (Finset.filter_subset _ _), hTc⟩
  refine ⟨T, hT, ?_⟩
  intro x hx
  have hxfilter : x ∈ S.filter (fun y => f y = z) := hTS hx
  exact (Finset.mem_filter.mp hxfilter).2

/-- Colorings that force a specified set of coordinates to color zero are in
bijection with arbitrary colorings of the complementary coordinates. -/
def zeroOnEquiv {α : Type*} (P : α → Prop) [DecidablePred P]
    (q : ℕ) (hq : 0 < q) :
    {f : α → Fin q // ∀ x, P x → f x = (⟨0, hq⟩ : Fin q)} ≃
      ({x : α // ¬ P x} → Fin q) where
  toFun f x := f.1 x.1
  invFun g :=
    ⟨(Equiv.piEquivPiSubtypeProd P (fun _ => Fin q)).symm
        (fun _ => (⟨0, hq⟩ : Fin q), g), by
      intro x hx
      simp [Equiv.piEquivPiSubtypeProd, hx]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : P x
    · simp [Equiv.piEquivPiSubtypeProd, hx, f.2 x hx]
    · simp [Equiv.piEquivPiSubtypeProd, hx]
  right_inv g := by
    funext x
    simp [Equiv.piEquivPiSubtypeProd, x.property]

open scoped Classical in
/-- Exact count for colorings fixed to zero on a prescribed coordinate set. -/
theorem card_colorings_zeroOn {α : Type*} [Fintype α]
    (P : α → Prop) [DecidablePred P] (q : ℕ) (hq : 0 < q) :
    Fintype.card {f : α → Fin q // ∀ x, P x → f x = (⟨0, hq⟩ : Fin q)} =
      q ^ Fintype.card {x : α // ¬ P x} := by
  rw [Fintype.card_congr (zeroOnEquiv P q hq)]
  simp

open scoped Classical in
/-- Total number of q-colorings of a finite point type. -/
theorem card_all_colorings {α : Type*} [Fintype α] (q : ℕ) :
    Fintype.card (α → Fin q) = q ^ Fintype.card α := by
  simp

open scoped Classical in
/-- Exact count when the forced-zero coordinates are a finite set. -/
theorem card_colorings_zeroOn_finset {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (q : ℕ) (hq : 0 < q) :
    Fintype.card {f : α → Fin q // ∀ x, x ∈ T → f x = (⟨0, hq⟩ : Fin q)} =
      q ^ (Fintype.card α - T.card) := by
  rw [Fintype.card_congr (zeroOnEquiv (fun x => x ∈ T) q hq)]
  simp [Fintype.card_subtype_compl]

end Green68FiniteColoring
