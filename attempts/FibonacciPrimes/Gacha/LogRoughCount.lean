import Gacha.PrimeRelativeCount

open Filter Topology

namespace MathGacha

/-- Prime indices whose least Fibonacci factor exceeds the real logarithmic threshold. -/
noncomputable def logarithmicallyRoughFibPrimes (c : ℝ) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (X+1)).filter fun p =>
    p.Prime ∧ c * (p:ℝ) * Real.log p < ((Nat.fib p).minFac:ℝ)

theorem uniformGoodSubsetLogRough (c : ℝ) (hc : 0 ≤ c) (X : ℕ) :
    goodFibPrimePrefix ⌈c*Real.log X⌉₊ X ⊆ logarithmicallyRoughFibPrimes c X := by
  classical
  intro p hp
  obtain ⟨hm,hpr,hg⟩ := Finset.mem_filter.mp hp
  have hpX : p ≤ X := by simpa using Finset.mem_range.mp hm
  have hl := Real.log_le_log (by exact_mod_cast hpr.pos : (0:ℝ) < p) (by exact_mod_cast hpX : (p:ℝ) ≤ (X:ℝ))
  have hceil := Nat.le_ceil (c*Real.log X)
  have hs : c*Real.log p ≤ (⌈c*Real.log X⌉₊:ℝ) := (mul_le_mul_of_nonneg_left hl hc).trans hceil
  apply Finset.mem_filter.mpr
  refine ⟨hm,hpr,?_⟩
  calc
    c*(p:ℝ)*Real.log p = c*Real.log p*p := by ring
    _ ≤ (⌈c*Real.log X⌉₊:ℝ)*p := mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)
    _ < _ := by exact_mod_cast hg

theorem fibonacciSieveExpSix_lt : Real.exp 6 < 2048/5 := by
  have h : Real.exp 1 < 68/25 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have H := pow_lt_pow_left₀ h (Real.exp_pos 1).le (by decide : 6 ≠ 0)
  rw [← Real.exp_nat_mul] at H
  norm_num only [Nat.cast_ofNat, mul_one] at H
  exact H.trans (by norm_num)

end MathGacha
