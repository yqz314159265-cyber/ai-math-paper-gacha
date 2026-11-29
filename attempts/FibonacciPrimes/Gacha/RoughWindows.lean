import Gacha.ChebyshevWindow
import Gacha.PrimeRelativeDensity
import Mathlib.Tactic

open Filter
open scoped Nat.Prime

namespace MathGacha

theorem roughWindowAt (N : ℕ) (hN : 128 ≤ N)
    (hrough : (9/10:ℝ) <
      ((logarithmicallyRoughFibPrimes (1/1073741824) (128*N)).card:ℝ) /
        (128*N).primeCounting) :
    (2/5:ℝ)*((128*N).primeCounting:ℝ) <
      ((logarithmicallyRoughFibPrimes (1/1073741824) (128*N)).filter
        (fun p => N<p)).card := by
  let R := logarithmicallyRoughFibPrimes (1/1073741824) (128*N)
  let T := Finset.range (N+1)
  have hY : 6 ≤ 128*N := by omega
  have hwindow := primeCounting_window_128 hN
  have hNcard : (N.primeCounting:ℝ) ≤ ((128*N).primeCounting:ℝ)/2 := by
    have hw : 2*(N.primeCounting:ℝ) ≤ ((128*N).primeCounting:ℝ) := by exact_mod_cast hwindow
    nlinarith
  have hpositive : 0 < ((128*N).primeCounting:ℝ) := by
    have h := primeCountingLowerSix (X:=128*N) hY
    have hterm : 0 < (Real.log 2/2)*((128*N:ℕ):ℝ)/Real.log ((128*N:ℕ):ℝ) := by
      have hc : 0 < Real.log 2/2 := div_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) (by norm_num)
      have hl : 0 < Real.log ((128*N:ℕ):ℝ) := Real.log_pos (by exact_mod_cast (show 1<128*N by omega))
      exact div_pos (mul_pos hc (by positivity)) hl
    exact lt_of_lt_of_le hterm h
  have hRcard : (9/10:ℝ)*((128*N).primeCounting:ℝ) < (R.card:ℝ) := by
    rw [lt_div_iff₀ hpositive] at hrough
    simpa [R] using hrough
  have hsubset : R ∩ T ⊆ (Finset.range (N+1)).filter Nat.Prime := by
    intro p hp
    rcases Finset.mem_inter.mp hp with ⟨hpR,hpT⟩
    have hpProp : p ≤ 128*N ∧ p.Prime ∧ (1/1073741824:ℝ)*(p:ℝ)*Real.log p < ((Nat.fib p).minFac:ℝ) := by
      simpa [R, logarithmicallyRoughFibPrimes] using hpR
    exact Finset.mem_filter.mpr ⟨hpT,hpProp.2.1⟩
  have hcount : ((Finset.range (N+1)).filter Nat.Prime).card = N.primeCounting :=
    (Nat.count_eq_card_filter_range (p:=Nat.Prime) (N+1)).symm
  have hTcard : ((R ∩ T).card:ℝ) ≤ N.primeCounting := by
    have hle := Finset.card_le_card hsubset
    rw [hcount] at hle
    exact_mod_cast hle
  have hdecompNat : R.card = (R \ T).card + (R ∩ T).card := by
    have hh := Finset.card_sdiff_add_card_inter R T
    omega
  have hdecomp : (R.card:ℝ) = ((R \ T).card:ℝ) + ((R ∩ T).card:ℝ) := by
    exact_mod_cast hdecompNat
  have hsdiff : (2/5:ℝ)*((128*N).primeCounting:ℝ) < ((R \ T).card:ℝ) := by
    nlinarith [hRcard,hTcard,hNcard]
  have hsubFilter : R \ T ⊆ R.filter (fun p => N<p) := by
    intro p hp
    have hmem := Finset.mem_sdiff.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨hmem.1,?_⟩
    by_contra hh
    exact hmem.2 (Finset.mem_range.mpr (by omega))
  exact hsdiff.trans_le (by exact_mod_cast Finset.card_le_card hsubFilter)

theorem eventually_rough_window_density : ∀ᶠ N : ℕ in atTop,
    (2/5:ℝ)*((128*N).primeCounting:ℝ) <
      ((logarithmicallyRoughFibPrimes (1/1073741824) (128*N)).filter
        (fun p => N<p)).card := by
  obtain ⟨X₀,hrough⟩ := Filter.eventually_atTop.1 nineTenthsLogRoughFibPrimes
  filter_upwards [Filter.eventually_ge_atTop (max X₀ 128)] with N hN
  exact roughWindowAt N (le_trans (le_max_right X₀ 128) hN)
    (hrough (128*N) (by have hh := le_trans (le_max_left X₀ 128) hN; omega))

/-- Every sufficiently large multiplicative window contains a prime index
with the logarithmic Fibonacci factor bound. -/
theorem eventually_exists_rough_window : ∀ᶠ N : ℕ in atTop,
    ∃ p, N<p ∧ p≤128*N ∧ p.Prime ∧
      (1/1073741824:ℝ)*(p:ℝ)*Real.log p < ((Nat.fib p).minFac:ℝ) := by
  filter_upwards [eventually_rough_window_density, Filter.eventually_ge_atTop (128:ℕ)] with N hrough hN
  have hY : 6≤128*N := by omega
  have hprimeCount : 0 < ((128*N).primeCounting:ℝ) := by
    have h := primeCountingLowerSix (X:=128*N) hY
    have hterm : 0 < (Real.log 2/2)*((128*N:ℕ):ℝ)/Real.log ((128*N:ℕ):ℝ) := by
      have hc : 0 < Real.log 2/2 := div_pos (Real.log_pos (by norm_num : (1:ℝ)<2)) (by norm_num)
      exact div_pos (mul_pos hc (by positivity)) (Real.log_pos (by exact_mod_cast (show 1<128*N by omega)))
    exact lt_of_lt_of_le hterm h
  have hcard : 0 < (((logarithmicallyRoughFibPrimes (1/1073741824) (128*N)).filter
      (fun p => N<p)).card:ℝ) := by nlinarith [hrough,hprimeCount]
  have hcardNat : 0 < ((logarithmicallyRoughFibPrimes (1/1073741824) (128*N)).filter
      (fun p => N<p)).card := by exact_mod_cast hcard
  obtain ⟨p,hp⟩ := Finset.card_pos.mp hcardNat
  have hpFilter := Finset.mem_filter.mp hp
  have hpRough := Finset.mem_filter.mp hpFilter.1
  have hpData : p≤128*N ∧ p.Prime ∧
      (1/1073741824:ℝ)*(p:ℝ)*Real.log p < ((Nat.fib p).minFac:ℝ) := by
    have hpBound : p≤128*N := Nat.le_of_lt_succ (Finset.mem_range.mp hpRough.1)
    exact ⟨hpBound,hpRough.2.1,hpRough.2.2⟩
  exact ⟨p,hpFilter.2,hpData.1,hpData.2.1,hpData.2.2⟩

end MathGacha
