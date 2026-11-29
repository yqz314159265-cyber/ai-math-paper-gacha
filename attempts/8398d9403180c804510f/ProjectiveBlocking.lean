import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic

namespace Green68Boundary

theorem points_on_submodule_eq_range {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] (W : Submodule K V) :
    {x : Projectivization K V | x.submodule ≤ W} =
      Set.range (Projectivization.map W.subtype Subtype.val_injective) := by
  ext x
  constructor
  · induction x using Projectivization.ind with
    | h v hv =>
      intro h
      change (Submodule.span K {v}) ≤ W at h
      have hw : v ∈ W := (Submodule.span_singleton_le_iff_mem v W).mp h
      let w : W := ⟨v, hw⟩
      have hn : w ≠ 0 := fun he => hv (congrArg Subtype.val he)
      exact ⟨Projectivization.mk K w hn, rfl⟩
  · rintro ⟨y, rfl⟩
    induction y using Projectivization.ind with
    | h w hw =>
      change Submodule.span K {(w : V)} ≤ W
      exact (Submodule.span_singleton_le_iff_mem _ W).mpr w.property

theorem points_on_line_card {p : ℕ} [Fact p.Prime]
    (W : Submodule (ZMod p) (Fin 3 → ZMod p)) (hW : Module.finrank (ZMod p) W = 2) :
    Set.ncard {x : Projectivization (ZMod p) (Fin 3 → ZMod p) | x.submodule ≤ W} = p + 1 := by
  rw [points_on_submodule_eq_range W,
    Set.ncard_range_of_injective (Projectivization.map_injective W.subtype Subtype.val_injective),
    Projectivization.card_of_finrank_two (ZMod p) W hW, Nat.card_zmod]

/-- The incidence bounds from the pinned Green 68 blocking-set variant. -/
def HasBlockingSet (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ B : Set (Projectivization (ZMod p) (Fin 3 → ZMod p)),
    ∀ W : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) W = 2 →
      1 ≤ Set.ncard {x ∈ B | x.submodule ≤ W} ∧ Set.ncard {x ∈ B | x.submodule ≤ W} ≤ 1000

/-- The same existential threshold and incidence bounds as in the original. -/
def Original : Prop :=
  ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ¬ HasBlockingSet p

theorem all_points_block {p : ℕ} [Fact p.Prime] (hp : p < 1000) : HasBlockingSet p := by
  refine ⟨Set.univ, ?_⟩
  intro W hW
  simp only [Set.mem_univ, true_and, points_on_line_card W hW]
  omega

theorem threshold_gt_997 {p₀ : ℕ}
    (h : ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p → ¬ HasBlockingSet p) : 997 < p₀ := by
  let : Fact (Nat.Prime 997) := ⟨by norm_num⟩
  by_contra! hle
  exact h 997 hle (all_points_block (by decide))

end Green68Boundary
