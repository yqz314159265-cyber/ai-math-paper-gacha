import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3343 : negativeRowCheck 3343 0 = true := by
  decide +kernel

theorem fib4722FermatAt3361 : negativeRowCheck 3361 0 = true := by
  decide +kernel

theorem fib4722FermatAt3391 : negativeRowCheck 3391 0 = true := by
  decide +kernel

def fib4722NegativeBlock03 : List (ℕ × ℕ) :=
  [(3329, 1192447801),
   (3331, 59957),
   (3343, 0),
   (3347, 749729),
   (3359, 443389),
   (3361, 0),
   (3371, 768589),
   (3373, 337301),
   (3389, 20333),
   (3391, 0),
   (3407, 3549214993),
   (3413, 470993),
   (3433, 295237)]

theorem fib4722RejectBlock03 : nonPrimeRows fib4722NegativeBlock03 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock03, List.all_cons, List.all_nil, fib4722FermatAt3343, fib4722FermatAt3361, fib4722FermatAt3391, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock03 {p : ℕ} (hp : p.Prime) (hlo : 3329 ≤ p) (hhi : p ≤ 3448) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 120, (3329+j.val).Coprime (Nat.factorial 68) →
      3329+j.val ∈ fib4722NegativeBlock03.map Prod.fst := by decide +kernel
  let j : Fin 120 := ⟨p-3329,by omega⟩
  have heq : 3329+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock03.map Prod.fst from
    by
      have hcop : (3329+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock03 hrow

end MathGacha
