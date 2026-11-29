import A005258PrimeMinusOne
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

/-!
For every prime `p`, scaling both arguments of the central binomial coefficient by `p`
preserves its p-adic valuation.  Iterating this identity transports the valuation-one
calculation at `p - 1` to every index `(p - 1) * p^r`.

-/

namespace AperyScaledCentral

open Nat OeisA5258PrimeMinusOne

/-- The valuation of a central binomial coefficient is its top factorial valuation minus
twice the valuation of the bottom factorial. -/
theorem central_choose_padicValNat_eq_factorial {p n : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.choose (2 * n) n) =
      padicValNat p (2 * n)! - 2 * padicValNat p n ! := by
  let : Fact p.Prime := ⟨hp⟩
  have hle : n ≤ 2 * n := by omega
  have hsub : 2 * n - n = n := by omega
  rw [Nat.choose_eq_factorial_div_factorial hle,
    padicValNat.div_of_dvd (Nat.factorial_mul_factorial_dvd_factorial hle), hsub,
    padicValNat.mul (factorial_ne_zero n) (factorial_ne_zero n)]
  omega

/-- Multiplying the two entries of a central binomial coefficient by its prime
preserves the p-adic valuation. -/
theorem central_choose_padicValNat_scale {p n : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.choose (2 * (p * n)) (p * n)) =
      padicValNat p (Nat.choose (2 * n) n) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [central_choose_padicValNat_eq_factorial hp,
      central_choose_padicValNat_eq_factorial hp]
  have htop : padicValNat p (2 * (p * n))! =
      padicValNat p (2 * n)! + 2 * n := by
    rw [show 2 * (p * n) = p * (2 * n) by ring]
    exact padicValNat_factorial_mul (p := p) (2 * n)
  have hbottom : padicValNat p (p * n)! = padicValNat p n ! + n :=
    padicValNat_factorial_mul (p := p) n
  omega

/-- Scaling a central binomial coefficient by any prime power leaves its valuation unchanged. -/
theorem central_choose_padicValNat_scale_pow {p q r : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.choose (2 * (p ^ r * q)) (p ^ r * q)) =
      padicValNat p (Nat.choose (2 * q) q) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ]
      have hidx : p ^ r * p * q = p * (p ^ r * q) := by ring
      rw [hidx]
      calc
        padicValNat p (Nat.choose (2 * (p * (p ^ r * q))) (p * (p ^ r * q))) =
            padicValNat p (Nat.choose (2 * (p ^ r * q)) (p ^ r * q)) :=
          central_choose_padicValNat_scale (n := p ^ r * q) hp
        _ = padicValNat p (Nat.choose (2 * q) q) := ih

/-- Every central binomial coefficient at index `(p - 1) * p^r` has p-adic
valuation exactly one. -/
theorem central_choose_padicValNat_prime_sub_one_scale {p r : ℕ} (hp : p.Prime) :
    padicValNat p
      (Nat.choose (2 * ((p - 1) * p ^ r)) ((p - 1) * p ^ r)) = 1 := by
  rw [show (p - 1) * p ^ r = p ^ r * (p - 1) by ring,
    central_choose_padicValNat_scale_pow hp]
  simpa only [Nat.mul_sub, Nat.mul_one] using central_choose_padicValNat_eq_one hp

end AperyScaledCentral
