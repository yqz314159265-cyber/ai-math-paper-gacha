import AperyScaledFamily
import AperyFamilies
import Mathlib.Tactic

/-!
An explicit scaled-family sequence outside the previously established
power-of-two and prime-minus-one index families.
-/

namespace AperyStrictExtension

def index (t : ℕ) : ℕ := 2 * 3 ^ (4 * t + 3)

theorem index_eq_scaled (t : ℕ) : index t = (3 - 1) * 3 ^ (4 * t + 3) := by
  norm_num [index]

/-- Every index in this sequence is covered by the scaled-family theorem at p=3. -/
theorem irreducible (t : ℕ) :
    Irreducible (OeisA5258.aperyPoly (index t)) := by
  have h := AperyFamilies.aperyPoly_irreducible_scaled_prime_sub_one 3 (4 * t + 3)
    (by norm_num : Nat.Prime 3)
  rw [index_eq_scaled]
  exact h

theorem three_dvd_index (t : ℕ) : 3 ∣ index t := by
  refine ⟨2 * 3 ^ (4 * t + 2), ?_⟩
  simp only [index]
  rw [show 4 * t + 3 = (4 * t + 2) + 1 by omega, pow_succ]
  ring

/-- No member of the sequence is a power of two. -/
theorem not_two_power (t r : ℕ) : index t ≠ 2 ^ r := by
  intro h
  have hdiv := three_dvd_index t
  rw [h] at hdiv
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow (by norm_num : Nat.Prime 3) hdiv
  have hle : 3 ≤ 2 := Nat.le_of_dvd (by norm_num) h32
  omega

theorem cube_mod_five (t : ℕ) : 3 ^ (4 * t + 3) ≡ 2 [MOD 5] := by
  have h4 : 3 ^ 4 ≡ 1 [MOD 5] := by norm_num [Nat.ModEq]
  have hpow : (3 ^ 4) ^ t ≡ 1 ^ t [MOD 5] := h4.pow t
  have hexp : 3 ^ (4 * t + 3) = (3 ^ 4) ^ t * 3 ^ 3 := by
    rw [pow_add, pow_mul]
  rw [hexp]
  calc
    (3 ^ 4) ^ t * 3 ^ 3 ≡ 1 ^ t * 3 ^ 3 [MOD 5] := hpow.mul (Nat.ModEq.refl _)
    _ ≡ 2 [MOD 5] := by norm_num [Nat.ModEq]

theorem index_add_one_dvd_five (t : ℕ) : 5 ∣ index t + 1 := by
  have hmod : index t ≡ 4 [MOD 5] := by
    dsimp [index]
    calc
      2 * 3 ^ (4 * t + 3) ≡ 2 * 2 [MOD 5] :=
        (cube_mod_five t).mul_left 2
      _ ≡ 4 [MOD 5] := by norm_num [Nat.ModEq]
  have hzero : index t + 1 ≡ 0 [MOD 5] := by
    calc
      index t + 1 ≡ 4 + 1 [MOD 5] := hmod.add (Nat.ModEq.refl _)
      _ ≡ 0 [MOD 5] := by norm_num [Nat.ModEq]
  exact (Nat.modEq_zero_iff_dvd.mp hzero)

/-- No member is one less than a prime: its successor has the proper divisor 5. -/
theorem not_prime_minus_one (t q : ℕ) (hq : q.Prime) : index t + 1 ≠ q := by
  intro heq
  have h5q : 5 ∣ q := by simpa [heq] using index_add_one_dvd_five t
  have hq5 : 5 = q := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 5) hq).mp h5q
  have hindex : 5 ≤ index t := by
    dsimp [index]
    have hexp : 3 ≤ 4 * t + 3 := by omega
    have hpow : 3 ^ 3 ≤ 3 ^ (4 * t + 3) :=
      pow_le_pow_right' (by norm_num : 1 ≤ (3 : ℕ)) hexp
    norm_num at hpow ⊢
    omega
  omega

theorem index_strictMono : StrictMono index := by
  intro a b hab
  unfold index
  have hexp : 4*a+3 < 4*b+3 := by omega
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right (by decide : 1 < 3) hexp) (by decide)

end AperyStrictExtension
