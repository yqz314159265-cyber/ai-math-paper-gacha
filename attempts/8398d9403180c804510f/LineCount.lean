import ProjectiveBlocking
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Green68Boundary

abbrev PlaneLines (p : ℕ) [Fact p.Prime] :=
  {W : Submodule (ZMod p) (Fin 3 → ZMod p) // Module.finrank (ZMod p) W = 2}

noncomputable def lineDualPointEquiv (p : ℕ) [Fact p.Prime] :
    PlaneLines p ≃ Projectivization (ZMod p) (Module.Dual (ZMod p) (Fin 3 → ZMod p)) where
  toFun W := Projectivization.mk'' W.val.dualAnnihilator (by
    have h := Subspace.finrank_add_finrank_dualAnnihilator_eq W.val
    rw [W.property, Module.finrank_fin_fun] at h
    omega)
  invFun x := ⟨x.submodule.dualCoannihilator, by
    have h := Subspace.finrank_add_finrank_dualCoannihilator_eq x.submodule
    rw [x.finrank_submodule, Module.finrank_fin_fun] at h
    omega⟩
  left_inv W := by
    apply Subtype.ext
    simp only [Projectivization.submodule_mk'', Subspace.dualAnnihilator_dualCoannihilator_eq]
  right_inv x := by
    apply Projectivization.submodule_injective
    simp only [Projectivization.submodule_mk'', Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem number_of_lines (p : ℕ) [Fact p.Prime] : Nat.card (PlaneLines p) = p^2 + p + 1 := by
  rw [Nat.card_congr (lineDualPointEquiv p)]
  have hr : Module.finrank (ZMod p) (Module.Dual (ZMod p) (Fin 3 → ZMod p)) = 3 :=
    Subspace.dual_finrank_eq.trans (Module.finrank_fin_fun (R := ZMod p))
  rw [Projectivization.card_of_finrank _ _ hr]
  simp [Finset.sum_range_succ]
  ring

theorem number_of_points (p : ℕ) [Fact p.Prime] :
    Nat.card (Projectivization (ZMod p) (Fin 3 → ZMod p)) = p^2 + p + 1 := by
  rw [Projectivization.card_of_finrank _ _ (Module.finrank_fin_fun (R := ZMod p))]
  simp [Finset.sum_range_succ]
  ring

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 2048 in
/-- Clearing denominators in both strict rational estimates at the chosen cutoff. -/
theorem finite_range_certificate :
    2 * ((10^18)^2 + 10^18 + 1) * 3^100 < (8:ℕ)^100 ∧
    2 * ((10^18)^2 + 10^18 + 1) * 600^1001 < (1001:ℕ)^1001 := by decide

end Green68Boundary
