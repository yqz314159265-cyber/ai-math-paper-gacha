import Gacha.Reduction
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic

open Filter

namespace MathGacha

/-- The logarithm of the least prime factor of the Fibonacci value at `n`. -/
noncomputable def fibLeastFactorLog (n : ℕ) : ℝ :=
  Real.log ((Nat.fib n).minFac : ℝ)

/-- The logarithmic excess detected by the least factor on one index. -/
noncomputable def fibLeastFactorLogExcess (n : ℕ) : ℝ :=
  2 * fibLeastFactorLog n - Real.log (Nat.fib n)

/-- Logarithmic mass of an actually prime Fibonacci value. -/
noncomputable def fibPrimeValueLogMass (n : ℕ) : ℝ :=
  if (Nat.fib n).Prime then Real.log (Nat.fib n) else 0

/-- For every Fibonacci value greater than one, twice the least-factor
logarithm minus the whole-value logarithm is bounded by its prime-value mass. -/
theorem fibLeastFactorLogExcess_le_primeValueLogMass {n : ℕ}
    (hn : 1 < Nat.fib n) :
    fibLeastFactorLogExcess n ≤ fibPrimeValueLogMass n := by
  by_cases hp : (Nat.fib n).Prime
  · have hmin : (Nat.fib n).minFac = Nat.fib n := Nat.Prime.minFac_eq hp
    unfold fibLeastFactorLogExcess fibLeastFactorLog fibPrimeValueLogMass
    rw [hmin]
    simp only [if_pos hp]
    linarith
  · have hsq := Nat.minFac_sq_le_self (by omega : 0 < Nat.fib n) hp
    have hmin : 0 < ((Nat.fib n).minFac : ℝ) := by
      exact_mod_cast Nat.minFac_pos (Nat.fib n)
    have hlog := Real.log_le_log
      (show (0 : ℝ) < ((Nat.fib n).minFac : ℝ) ^ 2 by positivity)
      (by exact_mod_cast hsq : ((Nat.fib n).minFac : ℝ) ^ 2 ≤ (Nat.fib n : ℝ))
    rw [Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    unfold fibLeastFactorLogExcess fibLeastFactorLog fibPrimeValueLogMass
    simp only [hp, if_false]
    linarith

/-- Finite-set form of the least-factor lower bound. The index set can be
arbitrary; every selected Fibonacci value must exceed one. -/
theorem fibPrimeValueLogMass_sum_ge_leastFactorLogExcess
    (s : Finset ℕ) (hpos : ∀ n ∈ s, 1 < Nat.fib n) :
    2 * (∑ n ∈ s, fibLeastFactorLog n) -
        (∑ n ∈ s, Real.log (Nat.fib n)) ≤
      ∑ n ∈ s, fibPrimeValueLogMass n := by
  calc
    2 * (∑ n ∈ s, fibLeastFactorLog n) -
        (∑ n ∈ s, Real.log (Nat.fib n)) =
        ∑ n ∈ s, fibLeastFactorLogExcess n := by
          simp only [fibLeastFactorLogExcess]
          rw [Finset.mul_sum, Finset.sum_sub_distrib]
    _ ≤ ∑ n ∈ s, fibPrimeValueLogMass n :=
      Finset.sum_le_sum fun n hn => fibLeastFactorLogExcess_le_primeValueLogMass (hpos n hn)

theorem fibLeastFactorLogExcess_sum_le_primeValueLogMass
    (s : Finset ℕ) (hpos : ∀ n ∈ s, 1 < Nat.fib n) :
    (∑ n ∈ s, fibLeastFactorLogExcess n) ≤
      ∑ n ∈ s, fibPrimeValueLogMass n :=
  Finset.sum_le_sum fun n hn => fibLeastFactorLogExcess_le_primeValueLogMass (hpos n hn)

/-- Positive prime-value mass is equivalent to the Fibonacci value being prime. -/
theorem fibPrimeValueLogMass_pos_iff {n : ℕ} (hn : 1 < Nat.fib n) :
    0 < fibPrimeValueLogMass n ↔ (Nat.fib n).Prime := by
  by_cases hp : (Nat.fib n).Prime
  · rw [fibPrimeValueLogMass, if_pos hp]
    exact ⟨fun _ => hp, fun _ => Real.log_pos (by exact_mod_cast hn)⟩
  · simp [fibPrimeValueLogMass, hp]

/-- Positive least-factor excess on arbitrarily distant dyadic windows of prime
indices forces prime Fibonacci values at arbitrarily large prime indices. -/
theorem original_of_positiveDyadicLeastFactorLogExcess
    (h : ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ 6 ≤ N ∧
      0 < ∑ n ∈ (Finset.Ioc N (2 * N)).filter Nat.Prime,
        fibLeastFactorLogExcess n) : Original := by
  rw [originalIffUnboundedPrimeIndices]
  intro B
  obtain ⟨N, hBN, h6N, hsum⟩ := h B
  let s := (Finset.Ioc N (2 * N)).filter Nat.Prime
  have hpos (n : ℕ) (hn : n ∈ s) : 1 < Nat.fib n := by
    have hnmem := (Finset.mem_filter.mp hn).1
    have hnN := (Finset.mem_Ioc.mp hnmem).1
    have hn3 : 3 ≤ n := by omega
    exact lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono hn3)
  have hmass := fibLeastFactorLogExcess_sum_le_primeValueLogMass s hpos
  have hsum' : 0 < ∑ n ∈ s, fibPrimeValueLogMass n := by
    have hs : 0 < ∑ n ∈ s, fibLeastFactorLogExcess n := by
      dsimp [s]
      exact hsum
    exact lt_of_lt_of_le hs hmass
  by_contra hnone
  have hz : ∀ n ∈ s, fibPrimeValueLogMass n = 0 := by
    intro n hn
    have hnmem := Finset.mem_filter.mp hn
    have hnlarge : B < n := by
      have hnN := (Finset.mem_Ioc.mp hnmem.1).1
      omega
    have hnotprime : ¬ (Nat.fib n).Prime := by
      intro hp
      exact hnone ⟨n, hnlarge, hnmem.2, hp⟩
    simp [fibPrimeValueLogMass, hnotprime]
  have hzero := Finset.sum_eq_zero hz
  linarith [hsum', hzero]

end MathGacha
