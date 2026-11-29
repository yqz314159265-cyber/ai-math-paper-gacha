import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3863 : negativeRowCheck 3863 0 = true := by
  decide +kernel

theorem fib4722FermatAt3881 : negativeRowCheck 3881 0 = true := by
  decide +kernel

theorem fib4722FermatAt3919 : negativeRowCheck 3919 0 = true := by
  decide +kernel

def fib4722NegativeBlock08 : List (ℕ × ℕ) :=
  [(3851, 30809),
   (3853, 986369),
   (3863, 0),
   (3877, 7753),
   (3881, 0),
   (3889, 622241),
   (3907, 914237),
   (3911, 211193),
   (3917, 321193),
   (3919, 0),
   (3923, 204248831857801),
   (3929, 10753252799822837),
   (3931, 2036257)]

theorem fib4722RejectBlock08 : nonPrimeRows fib4722NegativeBlock08 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock08, List.all_cons, List.all_nil, fib4722FermatAt3863, fib4722FermatAt3881, fib4722FermatAt3919, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock08 {p : ℕ} (hp : p.Prime) (hlo : 3851 ≤ p) (hhi : p ≤ 3942) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 92, (3851+j.val).Coprime (Nat.factorial 68) →
      3851+j.val ∈ fib4722NegativeBlock08.map Prod.fst := by decide +kernel
  let j : Fin 92 := ⟨p-3851,by omega⟩
  have heq : 3851+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock08.map Prod.fst from
    by
      have hcop : (3851+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock08 hrow

end MathGacha
