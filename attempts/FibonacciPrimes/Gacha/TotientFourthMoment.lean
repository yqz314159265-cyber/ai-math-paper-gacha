import Gacha.TotientMean

namespace MathGacha

/-- A fourth moment permits Cauchy–Schwarz when a sieve coefficient already
contains the squared totient ratio. -/
theorem totientFourthMoment (K : ℕ) :
    (∑ k ∈ Finset.Icc 1 K, ((k:ℝ)/k.totient)^4) ≤ (K:ℝ)*(Real.exp 6)^5 := by
  classical
  let s := smallPrimeSet K
  let g := phiSqExcess
  let h (r : ℕ) := (1+g r)^2-1
  have hpr (p) (hp : p∈s) : Nat.Prime p := (Finset.mem_filter.mp hp).2
  have hg (p) (hp : p∈s) : 0 ≤ g p := phiSqExcess_nonneg (hpr p hp)
  have hbound (p) (hp : p∈s) : g p ≤ 3 := by
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (hpr p hp).two_le
    have hr : (p:ℝ)/(p-1:ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
    have hsq := pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (by linarith)) hr 2
    dsimp [g,phiSqExcess]
    linarith only [hsq]
  have hh (p) (hp : p∈s) : 0 ≤ h p := by
    dsimp [h]
    nlinarith only [hg p hp,sq_nonneg (g p)]
  have hloc (k : ℕ) : localWeight s h k = (localWeight s g k)^2 := by
    unfold localWeight
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro p hp
    by_cases hd : p∣k <;> simp [hd,h]
  have hc : localCorrection s h ≤ (localCorrection s g)^5 := by
    unfold localCorrection
    rw [← Finset.prod_pow]
    apply Finset.prod_le_prod
    · intro p hp
      exact add_nonneg zero_le_one (div_nonneg (hh p hp) (Nat.cast_nonneg _))
    · intro p hp
      have hgp := hg p hp
      have hhp : h p ≤ 5*g p := by
        dsimp [h]
        nlinarith only [mul_le_mul_of_nonneg_right (hbound p hp) hgp]
      let x := g p/(p:ℝ)
      have hx : 0 ≤ x := div_nonneg hgp (Nat.cast_nonneg _)
      calc
        _ ≤ 1 + (5*g p)/(p:ℝ) := by gcongr
        _ = 1+5*x := by dsimp [x]; ring
        _ ≤ 1+5*x+x^2*(10+10*x+5*x^2+x^3) := le_add_of_nonneg_right (by positivity)
        _ = _ := by change _ = (1+x)^5; ring
  have hcorr : 0 ≤ localCorrection s g := Finset.prod_nonneg fun p hp =>
    add_nonneg zero_le_one (div_nonneg (hg p hp) (Nat.cast_nonneg _))
  calc
    _ = ∑ k ∈ Finset.Icc 1 K, localWeight s h k := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [hloc,localWeight_eq_totient_ratio (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]
      ring
    _ ≤ (K:ℝ)*localCorrection s h := mean_localWeight_le_correction s h hpr
      (fun p hp => (hpr p hp).pos) hh K
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (hc.trans (pow_le_pow_left₀ hcorr (phiSq_localCorrection_le_exp K) 5)) (Nat.cast_nonneg _)

/-- Weighted finite upper bound for arbitrary real filters on the slopes. -/
theorem totientWeightedFilter (K : ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 K, ((k:ℝ)/k.totient)^2*w k)^2 ≤
      ((K:ℝ)*(Real.exp 6)^5) * ∑ k ∈ Finset.Icc 1 K, (w k)^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 K)
    (fun k : ℕ => ((k:ℝ)/k.totient)^2) w
  have hh : (∑ k ∈ Finset.Icc 1 K, (((k:ℝ)/k.totient)^2)^2) ≤ (K:ℝ)*(Real.exp 6)^5 := by
    simpa only [← pow_mul] using totientFourthMoment K
  exact h.trans (mul_le_mul_of_nonneg_right hh (Finset.sum_nonneg fun i _ => sq_nonneg (w i)))

end MathGacha
