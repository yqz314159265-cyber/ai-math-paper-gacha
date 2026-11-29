import Gacha.AllIndexMangoldt
import Gacha.FactorMultiplicity
import Mathlib.NumberTheory.Chebyshev

open ArithmeticFunction

namespace MathGacha

/-- An explicit upper bound for the raw, all-index Mangoldt mass. Its
logarithmic saving comes from the exact support restriction to prime indices. -/
theorem allIndexMangoldtPrefixUpper {X : ℕ} (hX : 2≤X) :
    allIndexMangoldtPrefix (X+1) ≤ 8 * Real.log Real.goldenRatio * (X:ℝ)^2 / Real.log X := by
  classical
  let primes := (Finset.range (X+1)).filter Nat.Prime
  let mass (n : ℕ) := vonMangoldt (Nat.fib n)
  let M := (X:ℝ)*Real.log Real.goldenRatio
  have hphi : 0 < Real.log Real.goldenRatio := Real.log_pos Real.one_lt_goldenRatio
  have hXr : 1 < (X:ℝ) := by exact_mod_cast (show 1<X by omega)
  have hlog := Real.log_pos hXr
  have hcard : primes.card=X.primeCounting := (Nat.count_eq_card_filter_range (p:=Nat.Prime) _).symm
  have hsum : allIndexMangoldtPrefix (X+1) ≤ ∑ n ∈ primes, mass n := by
    rw [allIndexMangoldtPrefix_eq_primeIndexMangoldtPrefix]
    unfold primeIndexMangoldtPrefix
    calc
      _ ≤ ∑ n ∈ Finset.range (X+1), (if n.Prime then mass n else 0) := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => by
          split <;> positivity)
      _ = _ := (Finset.sum_filter ..).symm
  have hpoint : ∀ n ∈ primes, mass n ≤ M := by
    intro n hn
    obtain ⟨hx,hp⟩ := Finset.mem_filter.mp hn
    have hnX : n≤X := by have := Finset.mem_range.mp hx; omega
    have hf : (0:ℝ)<Nat.fib n := by exact_mod_cast Nat.fib_pos.mpr hp.pos
    have hF := Real.log_le_log hf (fib_le_goldenRatio_pow n)
    rw [Real.log_pow] at hF
    exact vonMangoldt_le_log.trans (hF.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hnX) hphi.le))
  have hmain : allIndexMangoldtPrefix (X+1) ≤ X.primeCounting*M := by
    exact hsum.trans ((Finset.sum_le_sum hpoint).trans_eq (by simp [hcard]))
  have hs : 0 < Real.sqrt (X:ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hslog := Real.log_sqrt (show (0:ℝ) ≤ X by positivity)
  have hxlog : Real.log X ≤ 2*Real.sqrt X := by linarith [Real.log_le_sub_one_of_pos hs]
  have hsqr := Real.mul_self_sqrt (show (0:ℝ) ≤ X by positivity)
  have hsbound : Real.sqrt X * Real.log X ≤ 2*(X:ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left hxlog hs.le,hsqr]
  have h4 : Real.log 4 ≤ 3 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  have hcheb : (X.primeCounting:ℝ) ≤ Real.log 4*X/Real.log (Real.sqrt X)+Real.sqrt X := by
    simpa using Chebyshev.pi_le_log4_mul_div hXr
  rw [hslog] at hcheb
  have hpi : (X.primeCounting:ℝ)*Real.log X ≤ 8*X := by
    have hx := mul_le_mul_of_nonneg_right hcheb hlog.le
    have hcancel : (Real.log 4*X/(Real.log X/2)+Real.sqrt X)*Real.log X =
        2*Real.log 4*X+Real.sqrt X*Real.log X := by field_simp
    rw [hcancel] at hx
    nlinarith only [hx,hsbound,mul_le_mul_of_nonneg_right h4 (show (0:ℝ)≤X by positivity)]
  rw [le_div_iff₀ hlog]
  calc
    _ ≤ X.primeCounting*M*Real.log X := mul_le_mul_of_nonneg_right hmain hlog.le
    _ = ((X.primeCounting:ℝ)*Real.log X)*M := by ring
    _ ≤ (8*(X:ℝ))*M := mul_le_mul_of_nonneg_right hpi (by dsimp [M]; positivity)
    _ = _ := by dsimp [M]; ring

end MathGacha
