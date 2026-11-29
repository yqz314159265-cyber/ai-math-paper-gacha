import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3767 : negativeRowCheck 3767 0 = true := by
  decide +kernel

theorem fib4722FermatAt3803 : negativeRowCheck 3803 0 = true := by
  decide +kernel

def fib4722NegativeBlock07 : List (ℕ × ℕ) :=
  [(3733, 22397),
   (3739, 7477),
   (3761, 60718637081),
   (3767, 0),
   (3769, 7537),
   (3779, 83137),
   (3793, 523433),
   (3797, 432857),
   (3803, 0),
   (3821, 19097357),
   (3823, 99397),
   (3833, 229981),
   (3847, 444490073)]

theorem fib4722RejectBlock07 : nonPrimeRows fib4722NegativeBlock07 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock07, List.all_cons, List.all_nil, fib4722FermatAt3767, fib4722FermatAt3803, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock07 {p : ℕ} (hp : p.Prime) (hlo : 3733 ≤ p) (hhi : p ≤ 3850) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 118, (3733+j.val).Coprime (Nat.factorial 68) →
      3733+j.val ∈ fib4722NegativeBlock07.map Prod.fst := by decide +kernel
  let j : Fin 118 := ⟨p-3733,by omega⟩
  have heq : 3733+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock07.map Prod.fst from
    by
      have hcop : (3733+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock07 hrow

end MathGacha
