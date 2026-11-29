import Gacha.PrefixFermat

namespace MathGacha

/-- Check one negative row. Positive `d` supplies a proper divisor; `d = 0`
selects the base-two Fermat rejection test. -/
def negativeRowCheck (p d : ℕ) : Bool :=
  if d = 0 then fermatReject (Nat.fastFib p) p (Nat.fastFib p) 2 1
  else decide (1 < d ∧ d < Nat.fastFib p ∧ Nat.fastFib p % d = 0)

/-- A finite table of negative rows, each indexed by `(p,d)`. -/
def nonPrimeRows (rows : List (ℕ × ℕ)) : Bool :=
  rows.all (fun row => negativeRowCheck row.1 row.2)

/-- Either row mode certifies that the corresponding Fibonacci value is not prime. -/
theorem notPrimeOfNegativeRowCheck {p d : ℕ}
    (hcheck : negativeRowCheck p d = true) : ¬ (Nat.fib p).Prime := by
  by_cases hd : d = 0
  · subst d
    simp [negativeRowCheck] at hcheck
    have hfast : ¬ (Nat.fastFib p).Prime := nonprimeOfFermatReject p hcheck
    rw [Nat.fastFib_eq] at hfast
    exact hfast
  · have hrow : 1 < d ∧ d < Nat.fastFib p ∧ Nat.fastFib p % d = 0 := by
      simpa [negativeRowCheck, hd] using hcheck
    have hdiv : d ∣ Nat.fib p := by
      rw [← Nat.fastFib_eq]
      exact Nat.dvd_of_mod_eq_zero hrow.2.2
    have hlt : d < Nat.fib p := by
      rw [← Nat.fastFib_eq]
      exact hrow.2.1
    intro hp
    rcases (Nat.dvd_prime hp).mp hdiv with hone | heq
    · exact (ne_of_gt hrow.1) hone
    · exact (ne_of_lt hlt) heq

/-- Every row in a fully passing table rules out primality at its index. -/
theorem notPrimeOfNonPrimeRows {rows : List (ℕ × ℕ)} {p d : ℕ}
    (hall : nonPrimeRows rows = true) (hmem : (p,d) ∈ rows) :
    ¬ (Nat.fib p).Prime := by
  have hrow := (List.all_eq_true.mp hall) (p,d) hmem
  exact notPrimeOfNegativeRowCheck hrow

end MathGacha
