import FranelCoprimeWitness
import Mathlib.Tactic

namespace OeisA242174

/-- Finite coprime-divisor certificate rows for order 3. -/
def franelCoprimeRows3 : List (ℕ × ℕ) := [
  (1, 2),
  (2, 5),
  (3, 7),
  (4, 173),
  (5, 563),
  (6, 949),
  (7, 41),
  (8, 369581),
  (9, 1320233),
  (10, 6649),
  (11, 3480199),
  (12, 5117311),
  (13, 94677161),
  (14, 12148537),
  (15, 823366169)]

theorem franelCoprimeRows3_check :
    franelCoprimeRowsCheck 3 franelCoprimeRows3 = true := by decide +kernel

theorem primitive_ne_one_of_franelCoprimeRows3 {n : ℕ}
    (hn : 0 < n) (hrow : ∃ d, (n, d) ∈ franelCoprimeRows3) :
    primitivePrimeDivisorFranel 3 n ≠ 1 := by
  rcases hrow with ⟨d, hd⟩
  exact primitive_ne_one_of_divisorCheck hn
    (franelCoprimeRowsCheck_sound franelCoprimeRows3_check hd)

/-- Finite coprime-divisor certificate rows for order 4. -/
def franelCoprimeRows4 : List (ℕ × ℕ) := [
  (1, 2),
  (2, 9),
  (3, 41),
  (4, 905),
  (5, 1771),
  (6, 349),
  (7, 47153),
  (8, 75617),
  (9, 2759279),
  (10, 189666347),
  (11, 124290421),
  (12, 643897693),
  (13, 59605284961),
  (14, 164488435159),
  (15, 1729774061)]

theorem franelCoprimeRows4_check :
    franelCoprimeRowsCheck 4 franelCoprimeRows4 = true := by decide +kernel

theorem primitive_ne_one_of_franelCoprimeRows4 {n : ℕ}
    (hn : 0 < n) (hrow : ∃ d, (n, d) ∈ franelCoprimeRows4) :
    primitivePrimeDivisorFranel 4 n ≠ 1 := by
  rcases hrow with ⟨d, hd⟩
  exact primitive_ne_one_of_divisorCheck hn
    (franelCoprimeRowsCheck_sound franelCoprimeRows4_check hd)

/-- Finite coprime-divisor certificate rows for order 5, omitting its exception at index four. -/
def franelCoprimeRows5 : List (ℕ × ℕ) := [
  (1, 2),
  (2, 17),
  (3, 61),
  (5, 51563),
  (6, 147947),
  (7, 52043),
  (8, 1408324913),
  (9, 1058841589),
  (10, 470802719071),
  (11, 184443341569),
  (12, 42413920754333),
  (13, 581224251842453),
  (14, 8054064163929353),
  (15, 14085820669179031)]

theorem franelCoprimeRows5_check :
    franelCoprimeRowsCheck 5 franelCoprimeRows5 = true := by decide +kernel

theorem primitive_ne_one_of_franelCoprimeRows5 {n : ℕ}
    (hn : 0 < n) (hrow : ∃ d, (n, d) ∈ franelCoprimeRows5) :
    primitivePrimeDivisorFranel 5 n ≠ 1 := by
  rcases hrow with ⟨d, hd⟩
  exact primitive_ne_one_of_divisorCheck hn
    (franelCoprimeRowsCheck_sound franelCoprimeRows5_check hd)

end OeisA242174
