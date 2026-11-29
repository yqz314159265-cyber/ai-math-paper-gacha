import Gacha.PrimePowerExtension
import Gacha.AllIndexMangoldt

open ArithmeticFunction

namespace MathGacha

/-- The only nonprime Fibonacci value carrying positive Mangoldt weight in this
range is the exceptional value eight at index six. -/
theorem fibMangoldtThrough4723 {n : ℕ} (hn : n ≤ 4723) :
    vonMangoldt (Nat.fib n) =
      (if (Nat.fib n).Prime then Real.log (Nat.fib n) else 0) +
      (if n = 6 then Real.log 2 else 0) := by
  by_cases hex : n = 6
  · subst n
    have he : Nat.fib 6 = 8 := by decide +kernel
    have hw : IsPrimePow (8 : ℕ) := by decide +kernel
    have hm : Nat.minFac 8 = 2 := by decide +kernel
    have hnp : ¬ Nat.Prime 8 := by decide +kernel
    simp [he, vonMangoldt_apply, hw, hm, hnp]
  by_cases hp : (Nat.fib n).Prime
  · simp [vonMangoldt_apply_prime hp, hp, hex]
  · have hw : ¬ IsPrimePow (Nat.fib n) := by
      intro h
      have hm := ((primePowerFibSupportThrough4723 hn).1 h).resolve_left hex
      exact hp ((fib_prime_indices_through_4723 n hn).2 hm)
    simp [vonMangoldt_apply, hw, hp, hex]

/-- All Mangoldt mass in the audited prefix above index six is supplied by the
explicit list of prime values. The prefix convention is lower-inclusive,
upper-exclusive. -/
theorem allIndexMangoldtPrefix_exact_through4723 {N : ℕ} (hN : N ≤ 4724) :
    allIndexMangoldtPrefix N =
      ∑ n ∈ (Finset.range N).filter (fun n => 6 < n ∧ n ∈ fibPrimeIndicesThrough4723),
        Real.log (Nat.fib n) := by
  classical
  unfold allIndexMangoldtPrefix
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  have hb := Finset.mem_range.mp hn
  have hn' : n ≤ 4723 := by omega
  by_cases h6 : 6 < n
  · have hne : n ≠ 6 := by omega
    simp only [h6, if_true, true_and, fibMangoldtThrough4723 hn',
      fib_prime_indices_through_4723 n hn', if_neg hne, add_zero]
  · simp [h6]

end MathGacha
