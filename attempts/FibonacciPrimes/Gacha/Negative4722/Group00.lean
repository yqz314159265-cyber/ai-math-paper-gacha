import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3001 : negativeRowCheck 3001 0 = true := by
  decide +kernel

theorem fib4722FermatAt3079 : negativeRowCheck 3079 0 = true := by
  decide +kernel

def fib4722NegativeBlock00 : List (ℕ × ℕ) :=
  [(2999, 59981),
   (3001, 0),
   (3011, 1734469484537233),
   (3019, 6037),
   (3023, 260181595652149),
   (3037, 12149),
   (3041, 1018682453236760057),
   (3049, 369118037),
   (3061, 299977),
   (3067, 12269),
   (3079, 0),
   (3083, 3132329),
   (3089, 129737)]

theorem fib4722RejectBlock00 : nonPrimeRows fib4722NegativeBlock00 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock00, List.all_cons, List.all_nil, fib4722FermatAt3001, fib4722FermatAt3079, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock00 {p : ℕ} (hp : p.Prime) (hlo : 2972 ≤ p) (hhi : p ≤ 3108) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 137, (2972+j.val).Coprime (Nat.factorial 68) →
      2972+j.val ∈ fib4722NegativeBlock00.map Prod.fst := by decide +kernel
  let j : Fin 137 := ⟨p-2972,by omega⟩
  have heq : 2972+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock00.map Prod.fst from
    by
      have hcop : (2972+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock00 hrow

end MathGacha
