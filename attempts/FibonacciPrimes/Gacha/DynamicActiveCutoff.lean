import Gacha.ActivePrimeIndexEscape
import Gacha.Drobot
import Gacha.Squares
import Mathlib.Tactic

open Finset BigOperators

namespace MathGacha

/-- Below `6*p-1`, a prime divisor of `F_p` can only be the first or
second allowed boundary: `2*p-1` or `4*p+1`. -/
theorem fibPrimeFactor_below_six_boundary {p q : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime)
    (hdiv : q ∣ Nat.fib p) (hbound : q < 6 * p - 1) :
    q = 2 * p - 1 ∨ q = 4 * p + 1 := by
  rcases primeFactorGap hp hp5 hq hdiv with hfirst | hgap
  · exact Or.inl hfirst
  have hpOdd : Odd p :=
    Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left (by omega))
  have hqOdd : Odd q :=
    Nat.odd_iff.mpr (hq.eq_two_or_odd.resolve_left (by omega))
  obtain ⟨k, hkpos, hkbound, hshape⟩ :=
    divisorProgressionUpTo hp hp5 hq hdiv (by omega : q ≤ 6 * p)
  have hEvenProd : Even (k * p) := by
    rcases hshape with hplus | hminus
    · rcases hqOdd with ⟨b, hb⟩
      refine ⟨b, ?_⟩
      omega
    · rcases hqOdd with ⟨b, hb⟩
      refine ⟨b + 1, ?_⟩
      omega
  have hkEven : Even k := by
    rcases Nat.even_mul.mp hEvenProd with hk | hpEven
    · exact hk
    · exact ((Nat.not_even_iff_odd.mpr hpOdd) hpEven).elim
  have hkCases : k = 2 ∨ k = 4 ∨ k = 6 := by
    rcases hkEven with ⟨j, rfl⟩
    omega
  have hk4 : k = 4 := by
    rcases hkCases with hk2 | hk4 | hk6
    · subst k
      rcases hshape with hplus | hminus <;> omega
    · exact hk4
    · subst k
      rcases hshape with hplus | hminus <;> omega
  subst k
  rcases hshape with hplus | hminus
  · exact Or.inr (by omega)
  · omega

/-- The two possible boundary primes that lie in a moving cutoff. -/
def movingBoundaryPrimeSet (p Y : ℕ) : Finset ℕ :=
  ({2 * p - 1, 4 * p + 1} : Finset ℕ) ∩ oddPrimesUpTo Y

/-- For every prime index `p>5`, below the next possible boundary `6*p-1`,
the active weight is exactly the product contributed by `2*p-1` and `4*p+1`.
The finite set in the right-hand side explicitly tests cutoff membership and
contains no other possible prime divisor. -/
theorem activePrimeWeight_fib_eq_two_boundary_factors {p Y : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hY : Y < 6 * p - 1) :
    activePrimeWeight (oddPrimesUpTo Y) (Nat.fib p) =
      activePrimeWeight (movingBoundaryPrimeSet p Y) (Nat.fib p) := by
  classical
  unfold activePrimeWeight
  symm
  apply Finset.prod_subset Finset.inter_subset_right
  intro q hq hqnot
  by_cases hdiv : q ∣ Nat.fib p
  · have hqprime : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hqY : q ≤ Y := by
      have hrange := (Finset.mem_filter.mp hq).1
      simp only [Finset.mem_range] at hrange
      omega
    obtain hqedge | hqedge := fibPrimeFactor_below_six_boundary hp hp5 hqprime hdiv
      (by omega)
    · have hmem : q ∈ movingBoundaryPrimeSet p Y := by
        apply Finset.mem_inter.mpr
        constructor
        · simp [hqedge]
        · exact hq
      exact False.elim (hqnot hmem)
    · have hmem : q ∈ movingBoundaryPrimeSet p Y := by
        apply Finset.mem_inter.mpr
        constructor
        · simp [hqedge]
        · exact hq
      exact False.elim (hqnot hmem)
  · simp [hdiv]

/-- If the cutoff stays below `2*p-1`, the weight is exactly one. -/
theorem activePrimeWeight_fib_eq_one_below_first_boundary {p Y : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) (hY : Y ≤ 2 * p - 2) :
    activePrimeWeight (oddPrimesUpTo Y) (Nat.fib p) = 1 := by
  classical
  rw [activePrimeWeight_fib_eq_two_boundary_factors hp hp5 (by omega)]
  have hempty : movingBoundaryPrimeSet p Y = ∅ := by
    unfold movingBoundaryPrimeSet
    ext q
    simp [oddPrimesUpTo]
    omega
  rw [hempty]
  simp [activePrimeWeight]

/-- In particular, a linearly growing cutoff `Y=p` never sees a prime divisor
of `F_p`, even though the corresponding complete-residue mean tends to zero. -/
theorem activePrimeWeight_fib_eq_one_at_index_cutoff {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    activePrimeWeight (oddPrimesUpTo p) (Nat.fib p) = 1 := by
  apply activePrimeWeight_fib_eq_one_below_first_boundary hp hp5
  omega

end MathGacha
