import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3547 : negativeRowCheck 3547 0 = true := by
  decide +kernel

theorem fib4722FermatAt3581 : negativeRowCheck 3581 0 = true := by
  decide +kernel

def fib4722NegativeBlock05 : List (ℕ × ℕ) :=
  [(3539, 188600389),
   (3541, 4440413),
   (3547, 0),
   (3557, 820267903849),
   (3559, 185069),
   (3571, 154295094677031831185919617),
   (3581, 0),
   (3583, 57329),
   (3593, 21557),
   (3607, 7213),
   (3613, 130069),
   (3617, 72341),
   (3623, 4366659853735194882941)]

theorem fib4722RejectBlock05 : nonPrimeRows fib4722NegativeBlock05 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock05, List.all_cons, List.all_nil, fib4722FermatAt3547, fib4722FermatAt3581, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock05 {p : ℕ} (hp : p.Prime) (hlo : 3539 ≤ p) (hhi : p ≤ 3630) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 92, (3539+j.val).Coprime (Nat.factorial 68) →
      3539+j.val ∈ fib4722NegativeBlock05.map Prod.fst := by decide +kernel
  let j : Fin 92 := ⟨p-3539,by omega⟩
  have heq : 3539+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock05.map Prod.fst from
    by
      have hcop : (3539+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock05 hrow

end MathGacha
