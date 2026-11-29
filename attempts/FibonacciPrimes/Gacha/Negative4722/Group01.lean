import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3167 : negativeRowCheck 3167 0 = true := by
  decide +kernel

theorem fib4722FermatAt3181 : negativeRowCheck 3181 0 = true := by
  decide +kernel

theorem fib4722FermatAt3203 : negativeRowCheck 3203 0 = true := by
  decide +kernel

def fib4722NegativeBlock01 : List (ℕ × ℕ) :=
  [(3109, 6217),
   (3119, 18713),
   (3121, 243437),
   (3137, 1080263593),
   (3163, 4085186934109),
   (3167, 0),
   (3169, 6337),
   (3181, 0),
   (3187, 6373),
   (3191, 2726225107284941),
   (3203, 0),
   (3209, 256721),
   (3217, 1023527675153)]

theorem fib4722RejectBlock01 : nonPrimeRows fib4722NegativeBlock01 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock01, List.all_cons, List.all_nil, fib4722FermatAt3167, fib4722FermatAt3181, fib4722FermatAt3203, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock01 {p : ℕ} (hp : p.Prime) (hlo : 3109 ≤ p) (hhi : p ≤ 3220) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 112, (3109+j.val).Coprime (Nat.factorial 68) →
      3109+j.val ∈ fib4722NegativeBlock01.map Prod.fst := by decide +kernel
  let j : Fin 112 := ⟨p-3109,by omega⟩
  have heq : 3109+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock01.map Prod.fst from
    by
      have hcop : (3109+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock01 hrow

end MathGacha
