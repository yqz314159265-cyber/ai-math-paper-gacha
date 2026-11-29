import Gacha.Frobenius
import Mathlib.Tactic

namespace MathGacha

/-- The two roots of the Fibonacci polynomial give a single modular power test. -/
theorem fibDvdIffRootPowerNegOne {p q : ℕ} (hpOdd : Odd p) (hq : q.Prime)
    (hq5 : 5 < q) (a : ZMod q) (ha : a ^ 2 = a + 1) :
    q ∣ Nat.fib p ↔ a ^ (2 * p) = -1 := by
  let : Fact q.Prime := ⟨hq⟩
  let b : ZMod q := 1 - a
  have hb : b ^ 2 = b + 1 := by
    dsimp [b]
    linear_combination ha
  have hab : a * b = -1 := by
    dsimp [b]
    linear_combination -ha
  have ha0 : a ≠ 0 := by
    intro hz
    simp [hz] at ha
  have hne : a ≠ b := by
    intro heq
    change a = 1 - a at heq
    have htwo : 2 * a = 1 := by linear_combination heq
    have hs : (2 * a - 1) ^ 2 = 5 := by linear_combination 4 * ha
    have hz : (5 : ZMod q) = 0 := by simpa [htwo] using hs.symm
    have hdiv : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp hz
    exact (Nat.not_le_of_lt hq5) (Nat.le_of_dvd (by decide) hdiv)
  have hBinet := fibPowerDifference ha hb p
  have hroots : (Nat.fib p : ZMod q) = 0 ↔ a ^ p = b ^ p := by
    constructor
    · intro h
      apply sub_eq_zero.mp
      rw [← hBinet, h, mul_zero]
    · intro h
      apply (mul_eq_zero.mp ?_).resolve_left (sub_ne_zero.mpr hne)
      rw [hBinet, h, sub_self]
  have hprod : b ^ p * a ^ p = -1 := by
    rw [← mul_pow, mul_comm b a, hab, hpOdd.neg_one_pow]
  have hsquare : a ^ (2 * p) = a ^ p * a ^ p := by rw [two_mul, pow_add]
  rw [← ZMod.natCast_eq_zero_iff, hroots, hsquare, ← hprod]
  exact ⟨fun h => congrArg (fun z => z * a ^ p) h,
    fun h => mul_right_cancel₀ (pow_ne_zero _ ha0) h⟩

theorem eighthBoundaryDvdIffPowerTest {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hqp : q = 8 * p + 1) (a : ZMod q) (ha : a ^ 2 = a + 1) :
    q ∣ Nat.fib p ↔ a ^ (2 * p) = -1 :=
  fibDvdIffRootPowerNegOne (hp.odd_of_ne_two (by omega)) hq (by omega) a ha

theorem eighthBoundary_positive_example : 89 ∣ Nat.fib 11 ∧
    (10 : ZMod 89) ^ 22 = -1 := by
  constructor
  · norm_num
  · decide

set_option maxRecDepth 8192 in
theorem eighthBoundary_negative_example : Nat.fib 71 % 569 = 84 ∧
    (337 : ZMod 569) ^ 142 = 483 := by
  constructor
  · norm_num
  · decide

end MathGacha
