import Gacha.CertifiedPrefix
import Gacha.F2971Result
import Gacha.Negative2970.Group00
import Gacha.Negative2970.Group01
import Gacha.Negative2970.Group02
import Gacha.Negative2970.Group03
import Gacha.Negative2970.Group04
import Gacha.Negative2970.Group05
import Gacha.Negative2970.Group06
import Gacha.Negative2970.Group07
import Gacha.Negative2970.Group08
import Gacha.Negative2970.Group09
import Gacha.Negative2970.Group10
import Gacha.Negative2970.Group11
import Gacha.Negative2970.Group12
import Gacha.Negative2970.Group13
import Gacha.Negative2970.Group14
import Gacha.Negative2970.Group15
import Gacha.Negative2970.Group16

namespace MathGacha

/-- The 22 indices at most 2971 with prime Fibonacci value. -/
def fibPrimeIndicesThrough2971 : List ℕ := fibPrimeIndicesThrough1000 ++ [2971]

/-- No Fibonacci value with index from 1001 through 2970 is prime. -/
theorem noFibPrimeFrom1001Through2970 {n : ℕ} (hnlo : 1001 ≤ n) (hnhi : n ≤ 2970) :
    ¬ (Nat.fib n).Prime := by
  have hsegments : (1001 ≤ n ∧ n ≤ 1102) ∨
      (1103 ≤ n ∧ n ≤ 1228) ∨
      (1229 ≤ n ∧ n ≤ 1326) ∨
      (1327 ≤ n ∧ n ≤ 1470) ∨
      (1471 ≤ n ∧ n ≤ 1578) ∨
      (1579 ≤ n ∧ n ≤ 1696) ∨
      (1697 ≤ n ∧ n ≤ 1822) ∨
      (1823 ≤ n ∧ n ≤ 1950) ∨
      (1951 ≤ n ∧ n ≤ 2080) ∨
      (2081 ≤ n ∧ n ≤ 2206) ∨
      (2207 ≤ n ∧ n ≤ 2332) ∨
      (2333 ≤ n ∧ n ≤ 2436) ∨
      (2437 ≤ n ∧ n ≤ 2590) ∨
      (2591 ≤ n ∧ n ≤ 2698) ∨
      (2699 ≤ n ∧ n ≤ 2802) ∨
      (2803 ≤ n ∧ n ≤ 2952) ∨
      (2953 ≤ n ∧ n ≤ 2970) := by omega
  rcases hsegments with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact noFibPrimeRangeGroup00 h.1 h.2
  · exact noFibPrimeRangeGroup01 h.1 h.2
  · exact noFibPrimeRangeGroup02 h.1 h.2
  · exact noFibPrimeRangeGroup03 h.1 h.2
  · exact noFibPrimeRangeGroup04 h.1 h.2
  · exact noFibPrimeRangeGroup05 h.1 h.2
  · exact noFibPrimeRangeGroup06 h.1 h.2
  · exact noFibPrimeRangeGroup07 h.1 h.2
  · exact noFibPrimeRangeGroup08 h.1 h.2
  · exact noFibPrimeRangeGroup09 h.1 h.2
  · exact noFibPrimeRangeGroup10 h.1 h.2
  · exact noFibPrimeRangeGroup11 h.1 h.2
  · exact noFibPrimeRangeGroup12 h.1 h.2
  · exact noFibPrimeRangeGroup13 h.1 h.2
  · exact noFibPrimeRangeGroup14 h.1 h.2
  · exact noFibPrimeRangeGroup15 h.1 h.2
  · exact noFibPrimeRangeGroup16 h.1 h.2

/-- Exact classification of prime Fibonacci values for indices through 2971. -/
theorem fib_prime_indices_through_2971 (n : ℕ) (hn : n ≤ 2971) :
    (Nat.fib n).Prime ↔ n ∈ fibPrimeIndicesThrough2971 := by
  constructor
  · intro hp
    by_cases hsmall : n ≤ 1000
    · exact List.mem_append_left _ ((fib_prime_indices_through_1000 n hsmall).mp hp)
    · by_cases hlast : n = 2971
      · subst n
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · have hnlo : 1001 ≤ n := by omega
        have hnhi : n ≤ 2970 := by omega
        exact (noFibPrimeFrom1001Through2970 hnlo hnhi hp).elim
  · intro hmem
    change n ∈ fibPrimeIndicesThrough1000 ++ [2971] at hmem
    rcases List.mem_append.mp hmem with hsmall | hlast
    · have hbound : n ≤ 1000 := by
        simp only [fibPrimeIndicesThrough1000, fibPrimeIndicesCoreThrough1000, furtherPrimeCandidates,
          List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsmall
        omega
      exact (fib_prime_indices_through_1000 n hbound).mpr hsmall
    · have hlastEq : n = 2971 := List.mem_singleton.mp hlast
      subst n
      exact fib2971Prime

#print axioms noFibPrimeFrom1001Through2970
#print axioms fib_prime_indices_through_2971

end MathGacha
