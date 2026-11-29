import Gacha.ActivePrimeIndexEscape
import Gacha.FactorRank
import Gacha.Squares
import Mathlib.Tactic

open Finset BigOperators

namespace MathGacha

/-- The first four possible odd prime divisors at a prime Fibonacci index. -/
def firstFourBoundaries (p : ℕ) : Finset ℕ :=
  {2 * p - 1, 4 * p + 1, 6 * p - 1, 8 * p + 1}

/-- A cutoff window ending before `10*p-1` only sees the first four
congruence-compatible prime factors. -/
theorem fibPrimeFactor_below_ten_boundary {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime)
    (hdiv : q ∣ Nat.fib p) (hbound : q < 10 * p - 1) :
    q ∈ firstFourBoundaries p := by
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
  have hpf : p = 2 * m + 1 := by omega
  have hfour := MathGacha.primeFactorAtOddIndex m q hq (by simpa [hpf] using hdiv)
  have hqLower := MathGacha.fibLeastFactorLinearBound hp hp5 hq hdiv
  have hqmod : q % 4 = 1 := by
    rcases hfour with htwo | hmod
    · omega
    · exact hmod
  have hqOdd : Odd q :=
    Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨k, hkpos, hk10, hshape⟩ :=
    MathGacha.divisorProgressionUpTo hp hp5 hq hdiv (by omega : q ≤ 10 * p)
  have hEvenProd : Even (k * p) := by
    rcases hshape with hplus | hminus
    ·
      rcases hqOdd with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      omega
    ·
      rcases hqOdd with ⟨b, hb⟩
      refine ⟨b + 1, ?_⟩
      omega
  have hkEven : Even k := by
    have hpOdd : Odd p :=
      Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
    rcases Nat.even_mul.mp hEvenProd with hk | hpEven
    · exact hk
    · exact ((Nat.not_even_iff_odd.mpr hpOdd) hpEven).elim
  have hkCases : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8 ∨ k = 10 := by
    rcases hkEven with ⟨j, rfl⟩
    omega
  rcases hkCases with hk2 | hk4 | hk6 | hk8 | hk10
  · subst k
    rcases hshape with hplus | hminus <;> simp [firstFourBoundaries] <;> omega
  · subst k
    rcases hshape with hplus | hminus <;> simp [firstFourBoundaries] <;> omega
  · subst k
    rcases hshape with hplus | hminus <;> simp [firstFourBoundaries] <;> omega
  · subst k
    rcases hshape with hplus | hminus <;> simp [firstFourBoundaries] <;> omega
  · subst k
    rcases hshape with hplus | hminus <;> simp [firstFourBoundaries] <;> omega

/-- Candidate boundary factors actually present in the cutoff. -/
def movingFirstFour (p : ℕ) (s : Finset ℕ) : Finset ℕ :=
  firstFourBoundaries p ∩ s

/-- Conditional product-reduction lemma: once the arithmetic support statement
above is supplied, all prime-index active weight factors reduce exactly to the
four possible boundary factors. -/
theorem activeWeight_eq_firstFour_of_support
    (p : ℕ) (s : Finset ℕ) (hSupport :
      ∀ q, q ∈ s → q ∣ Nat.fib p → q ∈ firstFourBoundaries p) :
    MathGacha.activePrimeWeight s (Nat.fib p) =
      MathGacha.activePrimeWeight (movingFirstFour p s) (Nat.fib p) := by
  classical
  unfold MathGacha.activePrimeWeight
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro q hq hqnot
  by_cases hdiv : q ∣ Nat.fib p
  · have hmem : q ∈ movingFirstFour p s :=
      Finset.mem_inter.mpr ⟨hSupport q hq hdiv, hq⟩
    exact False.elim (hqnot hmem)
  · simp [hdiv]

/-- Four-boundary reduction: instantiate `hSupport` with
`fibPrimeFactor_below_ten_boundary` and `s = oddPrimesUpTo Y`, using the
existing rank congruence `p | q-1 ∨ p | q+1` and the `q = 1 mod 4` lemma. -/
theorem movingCutoff_activeWeight_exact_four_factor
    {p Y : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hY : Y < 10 * p - 1) :
    MathGacha.activePrimeWeight (MathGacha.oddPrimesUpTo Y) (Nat.fib p) =
      MathGacha.activePrimeWeight
        (movingFirstFour p (MathGacha.oddPrimesUpTo Y)) (Nat.fib p) := by
  apply activeWeight_eq_firstFour_of_support p (MathGacha.oddPrimesUpTo Y)
  intro q hq hdiv
  have hqPrime : q.Prime := (Finset.mem_filter.mp hq).2.1
  have hqY : q ≤ Y := by
    have hrange := (Finset.mem_filter.mp hq).1
    simp only [Finset.mem_range] at hrange
    omega
  exact fibPrimeFactor_below_ten_boundary hp hp5 hqPrime hdiv (by omega)

end MathGacha
