import Gacha.FiniteNegativeTable
import Gacha.Index
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 50000

def fib4722NegativeBlock15 : List (ℕ × ℕ) :=
  [(4637, 556441),
   (4639, 9277),
   (4643, 92861),
   (4649, 27893),
   (4651, 7664849),
   (4657, 251477),
   (4663, 952467252409),
   (4673, 1678663066988817918998608309),
   (4679, 1225897),
   (4691, 8603293),
   (4703, 84653),
   (4721, 226609)]

theorem fib4722RejectBlock15 : nonPrimeRows fib4722NegativeBlock15 = true := by
  decide +kernel

theorem fib4722NoPrimeBlock15 {p : ℕ} (hp : p.Prime) (hlo : 4637 ≤ p) (hhi : p ≤ 4722) :
    ¬ (Nat.fib p).Prime := by
  have hcov : ∀ j : Fin 86, (4637+j.val).Coprime (Nat.factorial 68) →
      4637+j.val ∈ fib4722NegativeBlock15.map Prod.fst := by decide +kernel
  let j : Fin 86 := ⟨p-4637,by omega⟩
  have heq : 4637+j.val=p := by dsimp [j]; omega
  obtain ⟨⟨u,d⟩,hrow,he⟩ := List.mem_map.mp (show p ∈ fib4722NegativeBlock15.map Prod.fst from
    by
      have hcop : (4637+j.val).Coprime (Nat.factorial 68) := by
        rw [heq]
        exact hp.coprime_factorial_of_lt (by omega)
      have h := hcov j hcop
      rw [heq] at h
      exact h)
  change u=p at he
  subst u
  exact notPrimeOfNonPrimeRows fib4722RejectBlock15 hrow

end MathGacha
