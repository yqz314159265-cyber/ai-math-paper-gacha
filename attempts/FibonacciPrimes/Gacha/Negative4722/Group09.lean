import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt4001 : negativeRowCheck 4001 0 = true := by
  decide +kernel

theorem fib4722FermatAt4013 : negativeRowCheck 4013 0 = true := by
  decide +kernel

theorem fib4722FermatAt4049 : negativeRowCheck 4049 0 = true := by
  decide +kernel

def fib4722NegativeBlock09 : List (ℕ × ℕ) :=
  [(3943, 2384085001452985400941769),
   (3947, 31726253149584261996857),
   (3967, 7933),
   (3989, 341802051037347749),
   (4001, 0),
   (4003, 62550877),
   (4007, 1717500009503811998792473),
   (4013, 0),
   (4019, 24113),
   (4021, 1447561),
   (4027, 8053),
   (4049, 0),
   (4051, 4772077)]

theorem fib4722RejectBlock09 : nonPrimeRows fib4722NegativeBlock09 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock09, List.all_cons, List.all_nil, fib4722FermatAt4001, fib4722FermatAt4013, fib4722FermatAt4049, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock09 {p : ℕ} (hp : p.Prime) (hlo : 3943 ≤ p) (hhi : p ≤ 4056) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 114, (3943+j.val).Coprime (Nat.factorial 68) →
      3943+j.val ∈ fib4722NegativeBlock09.map Prod.fst := by decide +kernel
  let j : Fin 114 := ⟨p-3943,by omega⟩
  have heq : 3943+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock09.map Prod.fst from
    by
      have hcop : (3943+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock09 hrow

end MathGacha
