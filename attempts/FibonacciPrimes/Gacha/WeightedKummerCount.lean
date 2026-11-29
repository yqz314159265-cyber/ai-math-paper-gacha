import Gacha.KummerFilterCover
import Gacha.TotientFourthMoment

namespace MathGacha

/-- Convert slope-by-slope estimates for the modularly filtered prime pairs
into a count of exceptional prime indices. C and E represent the common
scale and the uniform per-slope additive error, respectively. -/
theorem weightedTestedFibCount {S : Finset ℕ} {X K : ℕ} {C E : ℝ} (hC : 0 ≤ C)
    (w : ℕ → ℝ)
    (hpair : ∀ k ∈ Finset.Icc 1 K, ((testedFibSlope S k X).card:ℝ) ≤
      C * (((k:ℝ)/k.totient)^2 * w k) + E) :
    ((badFibPrimePrefix K X).card:ℝ) ≤ 6 +
      C*Real.sqrt (((K:ℝ)*(Real.exp 6)^5) * ∑ k ∈ Finset.Icc 1 K, (w k)^2) + (K:ℝ)*E := by
  have hc := testedFibSlopeCover S X K
  have hc' : ((badFibPrimePrefix K X).card:ℝ) ≤
      6+∑ k ∈ Finset.Icc 1 K, ((testedFibSlope S k X).card:ℝ) := by exact_mod_cast hc
  have hm := Real.le_sqrt_of_sq_le (totientWeightedFilter K w)
  calc
    _ ≤ _ := hc'
    _ ≤ 6+∑ k ∈ Finset.Icc 1 K, (C*(((k:ℝ)/k.totient)^2*w k)+E) :=
      add_le_add_right (Finset.sum_le_sum hpair) _
    _ = 6+ C*(∑ k ∈ Finset.Icc 1 K, ((k:ℝ)/k.totient)^2*w k)+(K:ℝ)*E := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp [Nat.card_Icc,add_assoc]
    _ ≤ _ := by gcongr

end MathGacha
