import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace OeisA2326

noncomputable def a (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (2 * n + 1))

/-- Complete pinned order-lifting question, including the odd-prime hypotheses. -/
def PrimeSquareLift : Prop := ∀ (p : ℕ), p.Prime → p ≠ 2 →
  a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2)

end OeisA2326
