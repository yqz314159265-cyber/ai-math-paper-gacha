import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

theorem fib4722FermatAt3251 : negativeRowCheck 3251 0 = true := by
  decide +kernel

theorem fib4722FermatAt3271 : negativeRowCheck 3271 0 = true := by
  decide +kernel

def fib4722NegativeBlock02 : List (ℕ × ℕ) :=
  [(3221, 1913273),
   (3229, 193741),
   (3251, 0),
   (3253, 312289),
   (3257, 1732477838953946583449),
   (3259, 5905309),
   (3271, 0),
   (3299, 19793),
   (3301, 21680969),
   (3307, 220412975920176486269677),
   (3313, 328120742657481721),
   (3319, 6637),
   (3323, 1036643022171828309089)]

theorem fib4722RejectBlock02 : nonPrimeRows fib4722NegativeBlock02 = true := by
  simp only [nonPrimeRows, fib4722NegativeBlock02, List.all_cons, List.all_nil, fib4722FermatAt3251, fib4722FermatAt3271, Bool.true_and, Bool.and_true]
  decide +kernel

theorem fib4722NoPrimeBlock02 {p : ℕ} (hp : p.Prime) (hlo : 3221 ≤ p) (hhi : p ≤ 3328) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 108, (3221+j.val).Coprime (Nat.factorial 68) →
      3221+j.val ∈ fib4722NegativeBlock02.map Prod.fst := by decide +kernel
  let j : Fin 108 := ⟨p-3221,by omega⟩
  have heq : 3221+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock02.map Prod.fst from
    by
      have hcop : (3221+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock02 hrow

end MathGacha
