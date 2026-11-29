import Gacha.ActivePrimeWeight
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Defs.Filter

open Finset Filter BigOperators

set_option maxHeartbeats 1000000
open scoped Topology

namespace MathGacha

def oddPrimesUpTo (Y : ℕ) : Finset ℕ :=
  (Finset.range (Y + 1)).filter (fun q => q.Prime ∧ 2 < q)

noncomputable def oddPrimeRecipTerm (n : ℕ) : ℝ :=
  Set.indicator {q : ℕ | q.Prime ∧ 2 < q} (fun q : ℕ => (1 : ℝ) / q) n

noncomputable def oddPrimeRecipSum (Y : ℕ) : ℝ :=
  ∑ q ∈ oddPrimesUpTo Y, (1 : ℝ) / q

noncomputable def oddPrimeEulerProduct (Y : ℕ) : ℝ :=
  ∏ q ∈ oddPrimesUpTo Y, (1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2)

theorem oddPrimeRecipSum_eq_range (Y : ℕ) :
    oddPrimeRecipSum Y = ∑ n ∈ Finset.range (Y + 1), oddPrimeRecipTerm n := by
  classical
  unfold oddPrimeRecipSum oddPrimesUpTo
  rw [Finset.sum_filter]
  simp [oddPrimeRecipTerm, Set.indicator]

theorem not_summable_oddPrimeRecipTerm : ¬ Summable oddPrimeRecipTerm := by
  intro hs
  have hcof : oddPrimeRecipTerm =ᶠ[Filter.cofinite]
      (Set.indicator {q : ℕ | q.Prime} fun q : ℕ => (1 : ℝ) / q) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hn3 : 2 < n := by omega
    by_cases hp : n.Prime
    · simp [oddPrimeRecipTerm, Set.indicator, hp, hn3]
    · simp [oddPrimeRecipTerm, Set.indicator, hp]
  have hfull := hs.congr_cofinite hcof
  exact not_summable_one_div_on_primes hfull

theorem oddPrimeRecipSum_tendsto_atTop :
    Tendsto oddPrimeRecipSum atTop atTop := by
  have hnonneg : ∀ n, 0 ≤ oddPrimeRecipTerm n := by
    intro n
    by_cases h : n.Prime ∧ 2 < n
    · simp [oddPrimeRecipTerm, Set.indicator, h]
    · simp [oddPrimeRecipTerm, Set.indicator, h]
  have hseries :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hnonneg).mp
      not_summable_oddPrimeRecipTerm
  have hshift : Tendsto (fun Y : ℕ => Y + 1) atTop atTop :=
    tendsto_add_atTop_nat 1
  have h := hseries.comp hshift
  exact h.congr' (Eventually.of_forall fun Y => (oddPrimeRecipSum_eq_range Y).symm)

theorem oddEulerFactor_exp_bound {q : ℕ} (hq : q.Prime) :
    1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2 ≤ Real.exp (-1 / (2 * q)) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hqpos : (0 : ℝ) < q := by linarith
  have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
  let a : ℝ := ((q : ℝ) - 1) / (q : ℝ)^2
  have ha : 1 / (2 * (q : ℝ)) ≤ a := by
    dsimp [a]
    field_simp [hqne]
    nlinarith
  have hfactor : 1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2 = 1 - a := by
    dsimp [a]
    field_simp
    ring
  calc
    1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2 = 1 - a := hfactor
    _ ≤ Real.exp (-a) := by
      have h := Real.add_one_le_exp (-a)
      nlinarith [h]
    _ ≤ Real.exp (-1 / (2 * (q : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have ha' : 1 / (2 * (q : ℝ)) ≤ a := by simpa [one_div] using ha
      have hneg : -a ≤ -(1 / (2 * (q : ℝ))) := neg_le_neg ha'
      calc
        -a ≤ -(1 / (2 * (q : ℝ))) := hneg
        _ = -1 / (2 * (q : ℝ)) := by ring

theorem oddPrimeEulerProduct_le_exp_recip (Y : ℕ) :
    oddPrimeEulerProduct Y ≤ Real.exp (-(oddPrimeRecipSum Y) / 2) := by
  classical
  unfold oddPrimeEulerProduct
  calc
    _ ≤ ∏ q ∈ oddPrimesUpTo Y, Real.exp (-1 / (2 * (q : ℝ))) := by
      apply Finset.prod_le_prod
      · intro q hq
        have hp := (Finset.mem_filter.mp hq).2.1
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.pos
        have hqinv : 0 ≤ (1 : ℝ) / (q : ℝ) := by positivity
        have hqinvle : (1 : ℝ) / (q : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hqpos, one_mul]
          exact_mod_cast hp.one_le
        have hqinv2 : 0 ≤ 1 / (q : ℝ)^2 := by positivity
        exact add_nonneg (sub_nonneg.mpr hqinvle) hqinv2
      · intro q hq
        exact oddEulerFactor_exp_bound ((Finset.mem_filter.mp hq).2.1)
    _ = Real.exp (∑ q ∈ oddPrimesUpTo Y, (-1 / (2 * (q : ℝ)))) := by
      exact (Real.exp_sum (oddPrimesUpTo Y) _).symm
    _ = Real.exp (-(oddPrimeRecipSum Y) / 2) := by
      congr 1
      unfold oddPrimeRecipSum
      calc
        (∑ q ∈ oddPrimesUpTo Y, -1 / (2 * (q : ℝ))) =
            (∑ q ∈ oddPrimesUpTo Y, -(1 / (q : ℝ))) / 2 := by
              rw [Finset.sum_div]
              apply Finset.sum_congr rfl
              intro q hq
              ring
        _ = -(∑ q ∈ oddPrimesUpTo Y, (1 : ℝ) / q) / 2 := by
              rw [Finset.sum_neg_distrib]

theorem oddPrimeEulerProduct_tendsto_zero :
    Tendsto oddPrimeEulerProduct atTop (𝓝 0) := by
  have hhalf : Tendsto (fun Y => oddPrimeRecipSum Y / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) oddPrimeRecipSum_tendsto_atTop
  have hexp : Tendsto (fun Y => Real.exp (-(oddPrimeRecipSum Y) / 2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_div] using
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hhalf)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
  · filter_upwards [] with Y
    unfold oddPrimeEulerProduct
    exact Finset.prod_nonneg fun q hq => by
      have hp := (Finset.mem_filter.mp hq).2.1
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hp.pos
      have hqinvle : (1 : ℝ) / (q : ℝ) ≤ 1 := by
        rw [div_le_iff₀ hqpos, one_mul]
        exact_mod_cast hp.one_le
      have hqinv2 : 0 ≤ 1 / (q : ℝ)^2 := by positivity
      exact add_nonneg (sub_nonneg.mpr hqinvle) hqinv2
  · filter_upwards [] with Y
    exact oddPrimeEulerProduct_le_exp_recip Y

theorem activePrimeWeight_sq_le (s : Finset ℕ) (k : ℕ)
    (hp : ∀ q ∈ s, q.Prime) :
    activePrimeWeight s k ^ 2 ≤ activePrimeWeight s k := by
  classical
  unfold activePrimeWeight
  let w : ℝ := ∏ q ∈ s, (if q ∣ k then (q : ℝ)⁻¹ else 1)
  have hnonneg : 0 ≤ w := by
    dsimp [w]
    apply Finset.prod_nonneg
    intro q hq
    by_cases hd : q ∣ k
    · simp only [if_pos hd]
      positivity
    · simp [hd]
  have hle : w ≤ 1 := by
    dsimp [w]
    apply Finset.prod_le_one
    · intro q hq
      by_cases hd : q ∣ k
      · simp only [if_pos hd]
        positivity
      · simp [hd]
    · intro q hq
      by_cases hd : q ∣ k
      · simp only [if_pos hd]
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hp q hq).one_le
        simpa [one_div] using one_div_le_one_div_of_le (by norm_num) hq1
      · simp [hd]
  change w ^ 2 ≤ w
  have hmul : w * w ≤ w * 1 := mul_le_mul_of_nonneg_left hle hnonneg
  nlinarith

end MathGacha
