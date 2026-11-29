import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4073 : negativeRowCheck 4073 0 = true := by
  decide +kernel

theorem fib4722FermatAt4099 : negativeRowCheck 4099 0 = true := by
  decide +kernel

theorem fib4722FermatAt4127 : negativeRowCheck 4127 0 = true := by
  decide +kernel

theorem fib4722FermatAt4133 : negativeRowCheck 4133 0 = true := by
  decide +kernel

def fib4722NegativeBlock10 : List (ℕ × ℕ) :=
  [(4057, 16229),
   (4073, 0),
   (4079, 2443671793),
   (4091, 5727401),
   (4093, 106417),
   (4099, 0),
   (4111, 337330676816933),
   (4127, 0),
   (4129, 461217557),
   (4133, 0),
   (4139, 432973465348350984976772360892149101),
   (4153, 597187196741),
   (4157, 99709220021)]

theorem fib4722RejectBlock10 : nonPrimeRows fib4722NegativeBlock10 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock10, List.all_cons, List.all_nil, fib4722FermatAt4073, fib4722FermatAt4099, fib4722FermatAt4127, fib4722FermatAt4133, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock10 {p : ℕ} (hp : p.Prime) (hlo : 4057 ≤ p) (hhi : p ≤ 4158) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 102, (4057+j.val).Coprime (Nat.factorial 68) →
      4057+j.val ∈ fib4722NegativeBlock10.map Prod.fst := by decide +kernel
  let j : Fin 102 := ⟨p-4057,by omega⟩
  have heq : 4057+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock10.map Prod.fst from
    by
      have hcop : (4057+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock10 hrow

end MathGacha
