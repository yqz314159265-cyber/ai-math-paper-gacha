import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4243 : negativeRowCheck 4243 0 = true := by
  decide +kernel

def fib4722NegativeBlock11 : List (ℕ × ℕ) :=
  [(4159, 8317),
   (4177, 8353),
   (4201, 1940668753),
   (4211, 21262551769),
   (4217, 607249),
   (4219, 24611561813),
   (4229, 25373),
   (4231, 1049547295734941),
   (4241, 16938553),
   (4243, 0),
   (4253, 107515841),
   (4259, 1967657),
   (4261, 715849)]

theorem fib4722RejectBlock11 : nonPrimeRows fib4722NegativeBlock11 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock11, List.all_cons, List.all_nil, fib4722FermatAt4243, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock11 {p : ℕ} (hp : p.Prime) (hlo : 4159 ≤ p) (hhi : p ≤ 4270) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 112, (4159+j.val).Coprime (Nat.factorial 68) →
      4159+j.val ∈ fib4722NegativeBlock11.map Prod.fst := by decide +kernel
  let j : Fin 112 := ⟨p-4159,by omega⟩
  have heq : 4159+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock11.map Prod.fst from
    by
      have hcop : (4159+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock11 hrow

end MathGacha
