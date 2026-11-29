import Gacha.LogRoughCount
import Gacha.PrimeDensityLimits
import Gacha.PrimeSieveCutoff
import Gacha.RunningCutoff

open Filter Topology

namespace MathGacha

/-- The count at a single arbitrary endpoint, normalized by the full prime count. -/
theorem primeBadRatioUpper {X : ℕ} (hX : 6^64 ≤ X) (K : ℕ) :
    ((badFibPrimePrefix K X).card : ℝ) / X.primeCounting ≤
      (262144*Real.exp 6) * K / Real.log X +
      256*((K:ℝ)+1)*Real.log X / Real.sqrt X := by
  obtain ⟨U,hU,hl,he,hs⟩ := exists_prime_sieve_cutoff X hX
  have hh := primeBadRatioAtCutoff (K:=K) (a:=64) hU
    ((by decide : 6 ≤ 6^64).trans hX)
    (by simpa only [Nat.cast_add,Nat.cast_one] using hl) he
    (by simpa only [Nat.cast_add,Nat.cast_one] using hs)
  rw [show (64:ℝ)*64^2 = 262144 by norm_num] at hh
  exact hh

/-- With any sublogarithmic uniform threshold the exceptional set has
relative natural density zero among primes. -/
theorem badFibPrimeRelativeDensityZero (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ => (K n : ℝ)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((badFibPrimePrefix (K X) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity)
  · filter_upwards [eventually_ge_atTop (6^64 : ℕ)] with X hx
    exact primeBadRatioUpper hx (K X)
  · simpa [primeDensityEnvelope] using
      primeDensityEnvelope_tendsto K (262144*Real.exp 6) 256 0 hK

theorem goodFibPrimeRelativeDensityOne (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ => (K n : ℝ)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((goodFibPrimePrefix (K X) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) := by
  have hz := badFibPrimeRelativeDensityZero K hK
  have h1 : Tendsto (fun X : ℕ => 1-((badFibPrimePrefix (K X) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub hz
  apply h1.congr'
  filter_upwards [eventually_ge_atTop (6:ℕ)] with X hX
  exact (goodPrimeRatio_eq_one_sub hX).symm

/-- The threshold may depend on each individual index and may oscillate. -/
theorem pointwiseFibPrimeRelativeDensityOne (K : ℕ → ℕ)
    (hK : Tendsto (fun n : ℕ => (K n : ℝ)/Real.log n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((pointwiseGoodFibPrimes K X).card:ℝ)/X.primeCounting)
      atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (goodFibPrimeRelativeDensityOne (runningMax K) (runningMax_div_log_tendsto_zero K hK))
    tendsto_const_nhds
  · intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (Finset.card_le_card (uniformGoodSubsetPointwise (K:=K) (X:=X)
      (fun _ h => le_runningMax K h)))
  · intro X
    exact div_le_one_of_le₀ (Nat.cast_le.mpr (pointwiseGoodAtMostAll K X)) (Nat.cast_nonneg _)


/-- Rounding a logarithmic threshold up to a natural number preserves its coefficient. -/
theorem ceilLogRatioTendsTo (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun X : ℕ => (⌈c*Real.log X⌉₊:ℝ)/Real.log X) atTop (𝓝 c) := by
  have hu : Tendsto (fun X : ℕ => c+(Real.log (X:ℝ))⁻¹) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x:=c)).add primeDensity_log_inverse_tendsto_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hl := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
    exact (le_div_iff₀ hl).2 (Nat.le_ceil _)
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with X hx
    have hl := Real.log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X)
    apply (div_le_iff₀ hl).2
    calc
      _ ≤ c*Real.log X+1 := (Nat.ceil_lt_add_one (mul_nonneg hc hl.le)).le
      _ = _ := by field_simp


/-- A fixed logarithmic threshold retains any fraction strictly below
1 - 262144 exp(6) c of the prime indices at every sufficiently large endpoint. -/
theorem logarithmicRoughFraction (c d : ℝ) (hc : 0 ≤ c)
    (hd : d < 1-(262144*Real.exp 6)*c) :
    ∀ᶠ X : ℕ in atTop, d <
      ((logarithmicallyRoughFibPrimes c X).card:ℝ)/X.primeCounting := by
  let K (n : ℕ) := ⌈c*Real.log n⌉₊
  have h := primeDensityEnvelope_tendsto K (262144*Real.exp 6) 256 c (ceilLogRatioTendsTo c hc)
  have hlim : (262144 * Real.exp 6)*c < 1-d := by linarith only [hd]
  filter_upwards [h.eventually_lt_const hlim,eventually_ge_atTop (6^64:ℕ)] with X hx hX
  have hb := (primeBadRatioUpper hX (K X)).trans_lt hx
  have hg := goodPrimeRatio_eq_one_sub (K:=K X) ((by decide : 6 ≤ 6^64).trans hX)
  have hgood : d < ((goodFibPrimePrefix (K X) X).card:ℝ)/X.primeCounting := by
    linarith only [hb,hg]
  apply hgood.trans_le
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact Nat.cast_le.mpr (Finset.card_le_card (uniformGoodSubsetLogRough c hc X))

theorem nineTenthsLogRoughFibPrimes :
    ∀ᶠ X : ℕ in atTop, (9:ℝ)/10 <
      ((logarithmicallyRoughFibPrimes (1/1073741824) X).card:ℝ)/X.primeCounting := by
  apply logarithmicRoughFraction _ _ (by norm_num)
  linarith only [fibonacciSieveExpSix_lt]

theorem oneFifthLogRoughFibPrimes :
    ∀ᶠ X : ℕ in atTop, (1:ℝ)/5 <
      ((logarithmicallyRoughFibPrimes (1/134217728) X).card:ℝ)/X.primeCounting := by
  apply logarithmicRoughFraction _ _ (by norm_num)
  linarith only [fibonacciSieveExpSix_lt]

end MathGacha
