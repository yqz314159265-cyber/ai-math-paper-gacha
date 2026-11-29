import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3491 : negativeRowCheck 3491 0 = true := by
  decide +kernel

def fib4722NegativeBlock04 : List (ℕ × ℕ) :=
  [(3449, 69552533),
   (3457, 4079261),
   (3461, 44853641157778633),
   (3463, 23195173),
   (3467, 4104929),
   (3469, 5408672250005149),
   (3491, 0),
   (3499, 6997),
   (3511, 8686213),
   (3517, 295429),
   (3527, 247646172927517090203777593478634571887757977),
   (3529, 7057),
   (3533, 275573)]

theorem fib4722RejectBlock04 : nonPrimeRows fib4722NegativeBlock04 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock04, List.all_cons, List.all_nil, fib4722FermatAt3491, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock04 {p : ℕ} (hp : p.Prime) (hlo : 3449 ≤ p) (hhi : p ≤ 3538) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 90, (3449+j.val).Coprime (Nat.factorial 68) →
      3449+j.val ∈ fib4722NegativeBlock04.map Prod.fst := by decide +kernel
  let j : Fin 90 := ⟨p-3449,by omega⟩
  have heq : 3449+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock04.map Prod.fst from
    by
      have hcop : (3449+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock04 hrow

end MathGacha
