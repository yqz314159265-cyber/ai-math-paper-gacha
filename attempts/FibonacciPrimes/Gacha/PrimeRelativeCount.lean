import Gacha.PrimeIndexCounts

namespace MathGacha

/-- Normalize the two sieve errors by the Chebyshev lower bound on the
number of primes. The constants apply to every admissible cutoff. -/
theorem primeBadRatioAtCutoff {U X K : ℕ} {a : ℝ} (hU : 5 ≤ U) (hX : 6 ≤ X)
    (hscale : Real.log X ≤ a * Real.log (U+1:ℕ))
    (herr : finitePairError (U^2) ≤ 32 * Real.sqrt X)
    (hsmall : ((U+1:ℕ):ℝ) ≤ 2 * Real.sqrt X) :
    ((badFibPrimePrefix K X).card : ℝ) / X.primeCounting ≤
      (64 * a^2 * Real.exp 6) * K / Real.log X +
      256 * ((K:ℝ)+1) * Real.log X / Real.sqrt X := by
  let x : ℝ := X
  let l := Real.log x
  let u := Real.log (U+1:ℕ)
  let s := Real.sqrt x
  let k : ℝ := K
  let q : ℝ := X.primeCounting
  let b : ℝ := (badFibPrimePrefix K X).card
  have hx : 1 < x := by dsimp [x]; exact_mod_cast (show 1 < X by omega)
  have hl : 0 < l := Real.log_pos hx
  have hu : 0 < u := by
    apply Real.log_pos
    exact_mod_cast (show 1 < U+1 by omega)
  have hs : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hsq : s*s = x := Real.mul_self_sqrt (by linarith)
  have hk : 0 ≤ k := Nat.cast_nonneg K
  have he : 0 < Real.exp 6 := Real.exp_pos _
  have hsl : l ≤ a*u := hscale
  have hmain : 8*Real.exp 6*k*(x+1)/u^2 ≤
      16*a^2*Real.exp 6*k*x/l^2 := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hu) (sq_pos_of_pos hl)]
    have hpow := pow_le_pow_left₀ hl.le hsl 2
    calc
      _ ≤ 8*Real.exp 6*k*(2*x)*(a*u)^2 := by gcongr; linarith
      _ = _ := by ring
  have hrem : 2*k*finitePairError (U^2)+((U+1:ℕ):ℝ) ≤ 64*(k+1)*s := by
    have hmul := mul_le_mul_of_nonneg_left herr (show 0 ≤ 2*k by positivity)
    change ((U+1:ℕ):ℝ) ≤ 2*s at hsmall
    change 2*k*finitePairError (U^2) ≤ 2*k*(32*s) at hmul
    nlinarith only [hmul,hsmall,hs.le]
  have hb : b ≤ 16*a^2*Real.exp 6*k*x/l^2 + 64*(k+1)*s := by
    have hall := allPrimeBadCount_le (K:=K) (X:=X) hU
    change b ≤ 8*Real.exp 6*k*(x+1)/u^2 + 2*k*finitePairError (U^2)+_ at hall
    linarith only [hall,hmain,hrem]
  have hq : x/(4*l) ≤ q := by
    have H := primeCountingLowerSix hX
    change (Real.log 2/2)*x/l ≤ q at H
    apply le_trans _ H
    rw [div_le_div_iff₀ (by positivity) hl]
    have hL : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right hL (show 0 ≤ x*l by positivity)]
  have hq0 : 0 < q := lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hq
  change b / q ≤ 64*a^2*Real.exp 6*k/l + 256*(k+1)*l/s
  rw [div_le_iff₀ hq0]
  apply hb.trans
  calc
    _ = (64*a^2*Real.exp 6*k/l + 256*(k+1)*l/s)*(x/(4*l)) := by
      field_simp [ne_of_gt hl,ne_of_gt hs]
      rw [← hsq]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq (by positivity)


/-- Prime indices meeting their own threshold, counted without weights. -/
def pointwiseGoodFibPrimes (K : ℕ → ℕ) (X : ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter fun p => p.Prime ∧ K p*p < (Nat.fib p).minFac

theorem uniformGoodSubsetPointwise {K : ℕ → ℕ} {X H : ℕ}
    (h : ∀ p ≤ X, K p ≤ H) :
    goodFibPrimePrefix H X ⊆ pointwiseGoodFibPrimes K X := by
  intro p hp
  obtain ⟨hmem,hprime,hgood⟩ := Finset.mem_filter.mp hp
  have hpx := Finset.mem_range.mp hmem
  exact Finset.mem_filter.mpr ⟨hmem,hprime,
    (Nat.mul_le_mul_right p (h p (by omega))).trans_lt hgood⟩

theorem pointwiseGoodAtMostAll (K : ℕ → ℕ) (X : ℕ) :
    (pointwiseGoodFibPrimes K X).card ≤ X.primeCounting := by
  have h : pointwiseGoodFibPrimes K X ⊆ (Finset.range (X+1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hm,hprime,_⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm,hprime⟩
  exact (Finset.card_le_card h).trans_eq (Nat.count_eq_card_filter_range (p:=Nat.Prime) _).symm

theorem goodPrimeRatio_eq_one_sub {X K : ℕ} (hX : 6 ≤ X) :
    ((goodFibPrimePrefix K X).card : ℝ) / X.primeCounting =
      1 - ((badFibPrimePrefix K X).card : ℝ) / X.primeCounting := by
  have h : 0 < (X.primeCounting : ℝ) := by
    apply lt_of_lt_of_le _ (primeCountingLowerSix hX)
    have hlog : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
    positivity
  have hsum : ((goodFibPrimePrefix K X).card : ℝ) + (badFibPrimePrefix K X).card =
      (X.primeCounting:ℝ) := by exact_mod_cast allPrimeFibPrefixes K X
  field_simp [h.ne']
  linarith

end MathGacha
