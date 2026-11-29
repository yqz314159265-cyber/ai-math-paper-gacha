import Gacha.ActiveWeightDecay
import Mathlib.Tactic

open Finset BigOperators Filter
open scoped Topology

namespace MathGacha

/-- The modulus formed from all odd primes at most `Y`. -/
def oddPrimePrimorial (Y : ℕ) : ℕ := activePrimeModulus (oddPrimesUpTo Y)

theorem oddPrimePrimorial_pos (Y : ℕ) : 0 < oddPrimePrimorial Y := by
  unfold oddPrimePrimorial activePrimeModulus
  apply Finset.prod_pos
  intro q hq
  exact ((Finset.mem_filter.mp q.2).2.1).pos

/-- Mean of the active-prime weight over the complete residue system modulo
the odd-prime primorial. -/
noncomputable def activeOddWeightMean (Y : ℕ) : ℝ := by
  classical
  let _ : NeZero (oddPrimePrimorial Y) := ⟨(oddPrimePrimorial_pos Y).ne'⟩
  exact (∑ z : ZMod (oddPrimePrimorial Y),
      activePrimeWeight (oddPrimesUpTo Y) z.val) / (oddPrimePrimorial Y : ℝ)

theorem activeOddWeightMean_eq_eulerProduct (Y : ℕ) :
    activeOddWeightMean Y = oddPrimeEulerProduct Y := by
  classical
  let s := oddPrimesUpTo Y
  have hp : ∀ q ∈ s, q.Prime := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2.1
  have hpos : 0 < activePrimeModulus s := by
    unfold activePrimeModulus
    apply Finset.prod_pos
    intro q hq
    exact (hp q.1 q.2).pos
  let _ : NeZero (activePrimeModulus s) := ⟨hpos.ne'⟩
  let _ : ∀ q : ActivePrimeIndex s, NeZero q.1 := fun q =>
    ⟨(hp q.1 q.2).pos.ne'⟩
  unfold activeOddWeightMean oddPrimeEulerProduct
  dsimp only [oddPrimePrimorial]
  exact activePrimeWeight_crt_average (oddPrimesUpTo Y) hp

theorem activeOddWeightMean_tendsto_zero :
    Tendsto activeOddWeightMean atTop (𝓝 0) := by
  exact oddPrimeEulerProduct_tendsto_zero.congr'
    (Eventually.of_forall fun Y => (activeOddWeightMean_eq_eulerProduct Y).symm)

/-- Fraction of residues whose active weight is at least `ε`. -/
noncomputable def activeOddLargeWeightFraction (Y : ℕ) (ε : ℝ) : ℝ := by
  classical
  let _ : NeZero (oddPrimePrimorial Y) := ⟨(oddPrimePrimorial_pos Y).ne'⟩
  exact ((Finset.univ.filter fun z : ZMod (oddPrimePrimorial Y) =>
      ε ≤ activePrimeWeight (oddPrimesUpTo Y) z.val).card : ℝ) /
    oddPrimePrimorial Y

/-- Finite Markov bound on the complete residue system. No events from the
Fibonacci sequence are modeled by this statement. -/
theorem activeOddLargeWeightFraction_le_mean_div
    (Y : ℕ) {ε : ℝ} (hε : 0 < ε) :
    activeOddLargeWeightFraction Y ε ≤ activeOddWeightMean Y / ε := by
  classical
  let s := oddPrimesUpTo Y
  let P := oddPrimePrimorial Y
  have hPpos : 0 < P := oddPrimePrimorial_pos Y
  let _ : NeZero P := ⟨hPpos.ne'⟩
  let w : ZMod P → ℝ := fun z => activePrimeWeight s z.val
  let good : Finset (ZMod P) := Finset.univ.filter fun z => ε ≤ w z
  have hp : ∀ q ∈ s, q.Prime := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2.1
  have hnonneg : ∀ z : ZMod P, 0 ≤ w z := by
    intro z
    dsimp [w, activePrimeWeight]
    apply Finset.prod_nonneg
    intro q hq
    by_cases hd : q ∣ z.val
    · simp only [if_pos hd]
      positivity
    · simp [hd]
  have hmarkov : ε * (good.card : ℝ) ≤ ∑ z : ZMod P, w z := by
    have hgood : ε * (good.card : ℝ) ≤ ∑ z ∈ good, w z := by
      calc
        ε * (good.card : ℝ) = ∑ z ∈ good, ε := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
        _ ≤ ∑ z ∈ good, w z := by
          apply Finset.sum_le_sum
          intro z hz
          exact (Finset.mem_filter.mp hz).2
    exact hgood.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ good)
      (fun z _ _ => hnonneg z))
  have hmean : activeOddWeightMean Y = (∑ z : ZMod P, w z) / (P : ℝ) := by
    simp [activeOddWeightMean, P, w, s, oddPrimePrimorial]
  have hfrac : activeOddLargeWeightFraction Y ε = (good.card : ℝ) / P := by
    simp [activeOddLargeWeightFraction, good, P, s, w, oddPrimePrimorial]
  rw [hfrac, hmean]
  have hPposR : (0 : ℝ) < P := by exact_mod_cast hPpos
  have hden : 0 < ε * P := mul_pos hε hPposR
  calc
    (good.card : ℝ) / P = (ε * (good.card : ℝ)) / (ε * P) := by
      field_simp
    _ ≤ (∑ z : ZMod P, w z) / (ε * P) := div_le_div_of_nonneg_right hmarkov hden.le
    _ = ((∑ z : ZMod P, w z) / P) / ε := by field_simp

theorem activeOddLargeWeightFraction_tendsto_zero (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun Y => activeOddLargeWeightFraction Y ε) atTop (𝓝 0) := by
  have hupper : Tendsto (fun Y => activeOddWeightMean Y / ε) atTop (𝓝 0) := by
    simpa using activeOddWeightMean_tendsto_zero.div_const ε
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
  · filter_upwards [] with Y
    have hnonneg : 0 ≤ activeOddLargeWeightFraction Y ε := by
      simp [activeOddLargeWeightFraction]
      positivity
    exact hnonneg
  · filter_upwards [] with Y
    exact activeOddLargeWeightFraction_le_mean_div Y hε

end MathGacha
