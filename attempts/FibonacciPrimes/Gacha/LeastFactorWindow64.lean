import Gacha.LargePrefix
import Gacha.Primality
import Gacha.LeastFactorLogMass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace MathGacha

/-- The thirteen prime indices in the interval `(64,128]`. -/
def leastFactorWindow64 : Finset ℕ := {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127}

/-- A certified upper bound for the square of the least factor at each index.
The two explicit proper divisors at 89 and 97 improve the generic bound. -/
def leastFactorWindow64Bound (p : ℕ) : ℕ :=
  if p = 83 then Nat.fastFib 83 ^ 2
  else if p = 89 then 1069 ^ 2
  else if p = 97 then 193 ^ 2
  else Nat.fastFib p

theorem leastFactorWindow64_mem_bounds {p : ℕ} (hp : p ∈ leastFactorWindow64) :
    67 ≤ p ∧ p ≤ 127 := by
  simp [leastFactorWindow64] at hp
  omega

theorem leastFactorWindow64_eq_primeFilter :
    leastFactorWindow64 = (Finset.Ioc 64 128).filter Nat.Prime := by
  decide +kernel

theorem leastFactorWindow64_notPrimeValue {p : ℕ}
    (hp : p ∈ leastFactorWindow64) (hp83 : p ≠ 83) : ¬ (Nat.fib p).Prime := by
  have hbounds := leastFactorWindow64_mem_bounds hp
  intro hv
  have hclass := (fib_prime_indices_through_137 p (by omega)).mp hv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hclass
  omega

theorem leastFactorWindow64_fib83_eq : Nat.fib 83 = 99194853094755497 := by
  rw [← Nat.fastFib_eq]
  decide +kernel

theorem leastFactorWindow64_fib89_divisor : 1069 ∣ Nat.fib 89 := by
  rw [← Nat.fastFib_eq]
  exact Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem leastFactorWindow64_fib97_divisor : 193 ∣ Nat.fib 97 := by
  rw [← Nat.fastFib_eq]
  exact Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem leastFactorWindow64_pointwise_bound {p : ℕ}
    (hp : p ∈ leastFactorWindow64) :
    (Nat.fib p).minFac ^ 2 ≤ leastFactorWindow64Bound p := by
  by_cases h83 : p = 83
  · subst p
    have hpv : (Nat.fib 83).Prime := by
      rw [leastFactorWindow64_fib83_eq]
      exact primeValue83
    have hmin : (Nat.fib 83).minFac = Nat.fib 83 := Nat.Prime.minFac_eq hpv
    simp [hmin, leastFactorWindow64Bound, Nat.fastFib_eq]
  · by_cases h89 : p = 89
    · subst p
      have hmin : (Nat.fib 89).minFac ≤ 1069 :=
        Nat.minFac_le_of_dvd (by norm_num) leastFactorWindow64_fib89_divisor
      have hsquare := Nat.mul_le_mul hmin hmin
      simpa [leastFactorWindow64Bound, pow_two] using hsquare
    · by_cases h97 : p = 97
      · subst p
        have hmin : (Nat.fib 97).minFac ≤ 193 :=
          Nat.minFac_le_of_dvd (by norm_num) leastFactorWindow64_fib97_divisor
        have hsquare := Nat.mul_le_mul hmin hmin
        simpa [leastFactorWindow64Bound, pow_two] using hsquare
      · have hnot := leastFactorWindow64_notPrimeValue hp h83
        have hbounds := leastFactorWindow64_mem_bounds hp
        have hp3 : 3 ≤ p := by omega
        have hFib : 1 < Nat.fib p :=
          lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono hp3)
        have hsq := Nat.minFac_sq_le_self (by omega : 0 < Nat.fib p) hnot
        simpa [leastFactorWindow64Bound, h83, h89, h97, Nat.fastFib_eq] using hsq

theorem leastFactorWindow64_bound_product_lt :
    (∏ p ∈ leastFactorWindow64, leastFactorWindow64Bound p) <
      ∏ p ∈ leastFactorWindow64, Nat.fastFib p := by
  decide +kernel

theorem leastFactorWindow64_minFacSq_product_lt :
    (∏ p ∈ leastFactorWindow64, (Nat.fib p).minFac ^ 2) <
      ∏ p ∈ leastFactorWindow64, Nat.fib p := by
  have hle : (∏ p ∈ leastFactorWindow64, (Nat.fib p).minFac ^ 2) ≤
      ∏ p ∈ leastFactorWindow64, leastFactorWindow64Bound p := by
    apply Finset.prod_le_prod'
    intro p hp
    exact leastFactorWindow64_pointwise_bound hp
  have hlt := leastFactorWindow64_bound_product_lt
  have hlt' : (∏ p ∈ leastFactorWindow64, leastFactorWindow64Bound p) <
      ∏ p ∈ leastFactorWindow64, Nat.fib p := by
    simpa [Nat.fastFib_eq] using hlt
  exact hle.trans_lt hlt'

theorem leastFactorWindow64_log_excess_negative :
    (∑ p ∈ leastFactorWindow64,
      (2 * Real.log ((Nat.fib p).minFac : ℝ) - Real.log (Nat.fib p))) < 0 := by
  let m (p : ℕ) : ℝ := ((Nat.fib p).minFac : ℝ) ^ 2
  let f (p : ℕ) : ℝ := (Nat.fib p : ℝ)
  have hprodNat := leastFactorWindow64_minFacSq_product_lt
  have hprodCast : (∏ p ∈ leastFactorWindow64, m p) <
      ∏ p ∈ leastFactorWindow64, f p := by
    have hcast :
        (((∏ p ∈ leastFactorWindow64, (Nat.fib p).minFac ^ 2 : ℕ) : ℝ)) <
        (((∏ p ∈ leastFactorWindow64, Nat.fib p : ℕ) : ℝ)) := by exact_mod_cast hprodNat
    simpa [m, f, Nat.cast_prod, Nat.cast_pow] using hcast
  have hmpos : ∀ p ∈ leastFactorWindow64, 0 < m p := by
    intro p hp
    dsimp [m]
    exact pow_pos (by exact_mod_cast Nat.minFac_pos (Nat.fib p)) 2
  have hmne : ∀ p ∈ leastFactorWindow64, m p ≠ 0 := by
    intro p hp
    exact (hmpos p hp).ne'
  have hfne : ∀ p ∈ leastFactorWindow64, f p ≠ 0 := by
    intro p hp
    have hbounds := leastFactorWindow64_mem_bounds hp
    have hpv : 1 < Nat.fib p := by
      have hp3 : 3 ≤ p := by omega
      exact lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono hp3)
    dsimp [f]
    exact_mod_cast (by omega : Nat.fib p ≠ 0)
  have hprodPos : 0 < ∏ p ∈ leastFactorWindow64, m p := Finset.prod_pos hmpos
  have hlogprod := Real.log_lt_log hprodPos hprodCast
  have hsumEq :
      (∑ p ∈ leastFactorWindow64,
        (2 * Real.log ((Nat.fib p).minFac : ℝ) - Real.log (Nat.fib p))) =
      Real.log (∏ p ∈ leastFactorWindow64, m p) -
        Real.log (∏ p ∈ leastFactorWindow64, f p) := by
    have hterm (p : ℕ) (hp : p ∈ leastFactorWindow64) :
        2 * Real.log ((Nat.fib p).minFac : ℝ) = Real.log (m p) := by
      simp [m, Real.log_pow]
    have hm := Real.log_prod (s := leastFactorWindow64) (f := m) hmne
    have hf := Real.log_prod (s := leastFactorWindow64) (f := f) hfne
    calc
      _ = (∑ p ∈ leastFactorWindow64, Real.log (m p)) -
          (∑ p ∈ leastFactorWindow64, Real.log (f p)) := by
            rw [Finset.sum_sub_distrib]
            congr 1
            · apply Finset.sum_congr rfl
              intro p hp
              rw [hterm p hp]
      _ = _ := by rw [← hm, ← hf]
  rw [hsumEq]
  linarith

theorem leastFactorWindow64_containsPrimeValue :
    ∃ p ∈ (Finset.Ioc 64 128).filter Nat.Prime, (Nat.fib p).Prime := by
  have hpv : (Nat.fib 83).Prime := by
    rw [leastFactorWindow64_fib83_eq]
    exact primeValue83
  refine ⟨83, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
    by norm_num⟩, hpv⟩

/-- The prime-index window `(64,128]` contains a prime Fibonacci value even
though its total least-factor logarithmic excess is strictly negative. -/
theorem leastFactorWindow64_negative_excess_with_primeValue :
    (∑ p ∈ (Finset.Ioc 64 128).filter Nat.Prime, fibLeastFactorLogExcess p) < 0 ∧
      ∃ p ∈ (Finset.Ioc 64 128).filter Nat.Prime, (Nat.fib p).Prime := by
  have hnegative := leastFactorWindow64_log_excess_negative
  have hnegative' :
      (∑ p ∈ (Finset.Ioc 64 128).filter Nat.Prime,
        fibLeastFactorLogExcess p) < 0 := by
    simpa [leastFactorWindow64_eq_primeFilter, fibLeastFactorLogExcess,
      fibLeastFactorLog] using hnegative
  exact ⟨hnegative', leastFactorWindow64_containsPrimeValue⟩

end MathGacha
