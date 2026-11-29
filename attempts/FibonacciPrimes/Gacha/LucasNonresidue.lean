import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace MathGacha

/-- A residue -1 modulo any natural number congruent to 3 modulo 4
certifies that the represented natural number is not a square. -/
theorem nonSquareOfNegOneResidue {n m : ℕ} (hm : m % 4 = 3)
    (hn : (n : ZMod m) = -1) : ¬ IsSquare n := by
  have hJ : jacobiSym (-1) m = -1 := (jacobiSym.at_neg_one
    (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hm))).trans (ZMod.χ₄_nat_three_mod_four hm)
  have hns : ¬ IsSquare (-1 : ZMod m) := by
    simpa using ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  rintro ⟨a, rfl⟩
  apply hns
  exact ⟨(a:ZMod m), by simpa only [Nat.cast_mul] using hn.symm⟩

end MathGacha
