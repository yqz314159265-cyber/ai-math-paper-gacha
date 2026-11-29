import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3671 : negativeRowCheck 3671 0 = true := by
  decide +kernel

theorem fib4722FermatAt3691 : negativeRowCheck 3691 0 = true := by
  decide +kernel

theorem fib4722FermatAt3719 : negativeRowCheck 3719 0 = true := by
  decide +kernel

theorem fib4722FermatAt3727 : negativeRowCheck 3727 0 = true := by
  decide +kernel

def fib4722NegativeBlock06 : List (ℕ × ℕ) :=
  [(3631, 646914825538309),
   (3637, 225493),
   (3643, 335909775904288967303449),
   (3659, 702529),
   (3671, 0),
   (3673, 22037),
   (3677, 24496876687769328602057),
   (3691, 0),
   (3697, 7393),
   (3701, 214657),
   (3709, 7417),
   (3719, 0),
   (3727, 0)]

theorem fib4722RejectBlock06 : nonPrimeRows fib4722NegativeBlock06 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock06, List.all_cons, List.all_nil, fib4722FermatAt3671, fib4722FermatAt3691, fib4722FermatAt3719, fib4722FermatAt3727, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock06 {p : ℕ} (hp : p.Prime) (hlo : 3631 ≤ p) (hhi : p ≤ 3732) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 102, (3631+j.val).Coprime (Nat.factorial 68) →
      3631+j.val ∈ fib4722NegativeBlock06.map Prod.fst := by decide +kernel
  let j : Fin 102 := ⟨p-3631,by omega⟩
  have heq : 3631+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock06.map Prod.fst from
    by
      have hcop : (3631+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock06 hrow

end MathGacha
