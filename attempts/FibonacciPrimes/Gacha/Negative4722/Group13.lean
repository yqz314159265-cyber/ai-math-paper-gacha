import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4483 : negativeRowCheck 4483 0 = true := by
  decide +kernel

def fib4722NegativeBlock13 : List (ℕ × ℕ) :=
  [(4397, 105529),
   (4409, 710413081512050022217),
   (4421, 212209),
   (4423, 285283501),
   (4441, 3111453421),
   (4447, 17789),
   (4451, 165587872242817),
   (4457, 217778616962409977611733497981949),
   (4463, 52693212841),
   (4481, 1252985456077),
   (4483, 0),
   (4493, 141743811115746190157),
   (4507, 9013)]

theorem fib4722RejectBlock13 : nonPrimeRows fib4722NegativeBlock13 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock13, List.all_cons, List.all_nil, fib4722FermatAt4483, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock13 {p : ℕ} (hp : p.Prime) (hlo : 4397 ≤ p) (hhi : p ≤ 4512) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 116, (4397+j.val).Coprime (Nat.factorial 68) →
      4397+j.val ∈ fib4722NegativeBlock13.map Prod.fst := by decide +kernel
  let j : Fin 116 := ⟨p-4397,by omega⟩
  have heq : 4397+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock13.map Prod.fst from
    by
      have hcop : (4397+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock13 hrow

end MathGacha
