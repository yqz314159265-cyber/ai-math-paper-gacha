import FranelSource
import Mathlib.Tactic

namespace OeisA242174

theorem franel_five_two : franel 5 2 = 2 * 17 := by decide +kernel

theorem franel_five_four : franel 5 4 = 2 * 17 ^ 3 := by decide +kernel

/-- Both prime divisors of the fourth term have already appeared at index two. -/
theorem no_new_prime_at_five_four : primitivePrimeDivisorFranel 5 4 = 1 := by decide +kernel

theorem order_five_threshold_ge_five {N : ℕ}
    (h : ∀ n : ℕ, N ≤ n → primitivePrimeDivisorFranel 5 n ≠ 1) : 5 ≤ N := by
  by_contra hN
  exact h 4 (by omega) no_new_prime_at_five_four

end OeisA242174
