import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4583 : negativeRowCheck 4583 0 = true := by
  decide +kernel

def fib4722NegativeBlock14 : List (ℕ × ℕ) :=
  [(4513, 27077),
   (4517, 11611952631358501),
   (4519, 166017693169973),
   (4523, 434209),
   (4547, 1121494060070937956064825306697),
   (4549, 327529),
   (4561, 675029),
   (4567, 18269),
   (4583, 0),
   (4591, 251407080713),
   (4597, 183881),
   (4603, 27617),
   (4621, 337244335584529606401931289257)]

theorem fib4722RejectBlock14 : nonPrimeRows fib4722NegativeBlock14 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock14, List.all_cons, List.all_nil, fib4722FermatAt4583, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock14 {p : ℕ} (hp : p.Prime) (hlo : 4513 ≤ p) (hhi : p ≤ 4636) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 124, (4513+j.val).Coprime (Nat.factorial 68) →
      4513+j.val ∈ fib4722NegativeBlock14.map Prod.fst := by decide +kernel
  let j : Fin 124 := ⟨p-4513,by omega⟩
  have heq : 4513+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock14.map Prod.fst from
    by
      have hcop : (4513+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock14 hrow

end MathGacha
