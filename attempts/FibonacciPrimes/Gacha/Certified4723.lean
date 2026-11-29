import Gacha.Negative2970
import Gacha.Negative4722
import Gacha.F4723Result

namespace MathGacha

/-- The indices at most 4723 for which the Fibonacci value is prime, including index 4. -/
def fibPrimeIndicesThrough4723 : List ℕ := fibPrimeIndicesThrough2971 ++ [4723]

/-- Continuous classification through index 4723, including the new endpoint. -/
theorem fib_prime_indices_through_4723 (n : ℕ) (hn : n ≤ 4723) :
    (Nat.fib n).Prime ↔ n ∈ fibPrimeIndicesThrough4723 := by
  constructor
  · intro hprime
    by_cases hsmall : n ≤ 2971
    · exact List.mem_append_left _ ((fib_prime_indices_through_2971 n hsmall).mp hprime)
    · by_cases hlast : n = 4723
      · subst n
        exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
      · have hlo : 2972 ≤ n := by omega
        have hhi : n ≤ 4722 := by omega
        exact False.elim (noFibPrimeFrom2972Through4722 hlo hhi hprime)
  · intro hmem
    change n ∈ fibPrimeIndicesThrough2971 ++ [4723] at hmem
    rcases List.mem_append.mp hmem with hsmall | hlast
    · have hb : fibPrimeIndicesThrough2971.all (fun k => decide (k ≤ 2971)) = true := by decide +kernel
      have hbound : n ≤ 2971 := of_decide_eq_true ((List.all_eq_true.mp hb) n hsmall)
      exact (fib_prime_indices_through_2971 n hbound).mpr hsmall
    · have hidx : n = 4723 := List.mem_singleton.mp hlast
      subst n
      exact fib4723_prime

/-- Exact number of indices with prime Fibonacci value in the certified range. -/
theorem card_fib_prime_indices_through_4723 :
    ((Finset.range 4724).filter fun n => (Nat.fib n).Prime).card = 23 := by
  have hset : ((Finset.range 4724).filter fun n => (Nat.fib n).Prime) =
      fibPrimeIndicesThrough4723.toFinset := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
    by_cases h : n ≤ 4723
    · rw [fib_prime_indices_through_4723 n h, and_iff_right (by omega : n < 4724)]
    · have hb : fibPrimeIndicesThrough4723.all (fun k => decide (k ≤ 4723)) = true := by decide +kernel
      have hn : n ∉ fibPrimeIndicesThrough4723 := fun hm =>
        h (of_decide_eq_true ((List.all_eq_true.mp hb) n hm))
      simp [hn, show ¬n < 4724 by omega]
  rw [hset]
  decide +kernel

end MathGacha
