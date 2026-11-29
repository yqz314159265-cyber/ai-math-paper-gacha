import Gacha.ConcretePairCount
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Real.Sqrt

namespace MathGacha

/-- The largest integer with U^64 ≤ X supplies a valid cutoff at every large endpoint. -/
theorem exists_prime_sieve_cutoff (X : ℕ) (hX : 6^64 ≤ X) :
    ∃ U : ℕ, 5 ≤ U ∧ Real.log (X:ℝ) ≤ 64 * Real.log (U+1:ℕ) ∧
      finitePairError (U^2) ≤ 32 * Real.sqrt X ∧ ((U+1:ℕ):ℝ) ≤ 2 * Real.sqrt X := by
  let U := Nat.findGreatest (fun i => i^64 ≤ X) (X+1)
  have h6 : 6 ≤ X := (by decide : 6 ≤ 6^64).trans hX
  have hU : 6 ≤ U := Nat.le_findGreatest (by omega) hX
  have hlo : U^64 ≤ X := Nat.findGreatest_spec (P:=fun i => i^64 ≤ X) (m:=6) (by omega) hX
  have hUX : U ≤ X := (Nat.le_self_pow (by decide : 64 ≠ 0) U).trans hlo
  have hhi : X < (U+1)^64 := by
    by_contra! hh
    have hcon : U+1 ≤ U := Nat.le_findGreatest (by omega) hh
    omega
  have h1 : (1:ℝ) ≤ U := by exact_mod_cast (show 1 ≤ U by omega)
  have hlog := Real.log_le_log (by exact_mod_cast (show 0 < X by omega) : (0:ℝ)<X)
    (by exact_mod_cast hhi.le : (X:ℝ) ≤ ((U+1:ℕ):ℝ)^64)
  rw [Real.log_pow] at hlog
  have hroot : (U:ℝ)^32 ≤ Real.sqrt X := by
    apply Real.le_sqrt_of_sq_le
    rw [← pow_mul]
    exact_mod_cast hlo
  have h24 := (pow_le_pow_right₀ h1 (by decide : 24 ≤ 32)).trans hroot
  have h1root : (U:ℝ) ≤ Real.sqrt X :=
    (le_self_pow₀ h1 (by decide : 32 ≠ 0)).trans hroot
  refine ⟨U,by omega,by simpa only [Nat.cast_ofNat] using hlog,?_,?_⟩
  · exact (finitePairError_sq_le (by omega : 1 ≤ U)).trans
      (mul_le_mul_of_nonneg_left h24 (by norm_num))
  · push_cast
    linarith

end MathGacha
