import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4273 : negativeRowCheck 4273 0 = true := by
  decide +kernel

theorem fib4722FermatAt4289 : negativeRowCheck 4289 0 = true := by
  decide +kernel

def fib4722NegativeBlock12 : List (ℕ × ℕ) :=
  [(4271, 63512836911137),
   (4273, 0),
   (4283, 38118701),
   (4289, 0),
   (4297, 17189),
   (4327, 288841530709437797247701),
   (4337, 54793657),
   (4339, 8677),
   (4349, 273279643849),
   (4357, 8713),
   (4363, 26177),
   (4373, 349841),
   (4391, 1141661)]

theorem fib4722RejectBlock12 : nonPrimeRows fib4722NegativeBlock12 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock12, List.all_cons, List.all_nil, fib4722FermatAt4273, fib4722FermatAt4289, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock12 {p : ℕ} (hp : p.Prime) (hlo : 4271 ≤ p) (hhi : p ≤ 4396) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 126, (4271+j.val).Coprime (Nat.factorial 68) →
      4271+j.val ∈ fib4722NegativeBlock12.map Prod.fst := by decide +kernel
  let j : Fin 126 := ⟨p-4271,by omega⟩
  have heq : 4271+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock12.map Prod.fst from
    by
      have hcop : (4271+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock12 hrow

end MathGacha
