import Mathlib.Tactic

/-!
Finite, kernel-checkable residue certificates for the two known base-2
Wieferich primes. `powMod` keeps every intermediate value reduced; the bridge
lemma below identifies the displayed quotient residue with
`(2^(p-1)-1)/p^2 mod p`, rather than merely with a quotient of a residue.
-/
namespace OeisA2326Finite

/-- Iterated modular multiplication, with the exponent as the recursion index. -/
def powMod (a : ℕ) : ℕ → ℕ → ℕ
  | 0, m => 1 % m
  | n + 1, m => (powMod a n m * a) % m

/-- The recurrence computes the ordinary power modulo the requested modulus. -/
theorem powMod_eq_pow_mod (a n m : ℕ) : powMod a n m = a ^ n % m := by
  induction n with
  | zero => simp [powMod]
  | succ n ih =>
      change (powMod a n m * a) % m = a ^ (n + 1) % m
      rw [ih, Nat.pow_succ]
      simp [Nat.mul_mod]

/-- From a residue modulo p^3 that is 1 modulo p^2, recover the actual
second-order quotient modulo p. -/
lemma quotient_mod_of_cube_residue {p x r : ℕ} (hp : 0 < p)
    (hmod : x % p ^ 3 = r) (hr : r % p ^ 2 = 1) :
    ((x - 1) / p ^ 2) % p = ((r - 1) / p ^ 2) % p := by
  have hmodx := Nat.mod_add_div x (p ^ 3)
  rw [hmod] at hmodx
  have hmodr := Nat.mod_add_div r (p ^ 2)
  rw [hr] at hmodr
  have hrsub : r - 1 = p ^ 2 * (r / p ^ 2) := by omega
  have hp3 : p ^ 3 = p ^ 2 * p := by ring
  have hprod : p ^ 3 * (x / p ^ 3) = p ^ 2 * (p * (x / p ^ 3)) := by
    rw [hp3]
    ring
  have hmain : x - 1 = (r - 1) + p ^ 2 * (p * (x / p ^ 3)) := by
    calc
      x - 1 = (r + p ^ 3 * (x / p ^ 3)) - 1 := by
        exact congrArg (fun t : ℕ => t - 1) hmodx.symm
      _ = (1 + p ^ 2 * (r / p ^ 2) + p ^ 3 * (x / p ^ 3)) - 1 := by
        exact congrArg (fun t : ℕ => t + p ^ 3 * (x / p ^ 3) - 1) hmodr.symm
      _ = p ^ 2 * (r / p ^ 2) + p ^ 3 * (x / p ^ 3) := by omega
      _ = p ^ 2 * (r / p ^ 2) + p ^ 2 * (p * (x / p ^ 3)) := by rw [hprod]
      _ = (r - 1) + p ^ 2 * (p * (x / p ^ 3)) := by rw [hrsub]
  have hquot : (x - 1) / p ^ 2 = (r - 1) / p ^ 2 + p * (x / p ^ 3) := by
    rw [hmain, Nat.add_mul_div_left _ _ (pow_pos hp 2)]
  rw [hquot]
  simp [Nat.add_mod]

/-! ### Low-exponent calibration -/

theorem residue_3_mod_p2 : powMod 2 (3 - 1) (3 ^ 2) = 4 := by decide +kernel
theorem residue_3_mod_p3 : powMod 2 (3 - 1) (3 ^ 3) = 4 := by decide +kernel
theorem residue_5_mod_p2 : powMod 2 (5 - 1) (5 ^ 2) = 16 := by decide +kernel
theorem residue_5_mod_p3 : powMod 2 (5 - 1) (5 ^ 3) = 16 := by decide +kernel

/-! ### p = 1093 -/

theorem residue_1093_mod_p2 : powMod 2 (1093 - 1) (1093 ^ 2) = 1 := by decide +kernel
theorem residue_1093_mod_p3 : powMod 2 (1093 - 1) (1093 ^ 3) = 581794064 := by decide +kernel

theorem quotient_1093_mod_p :
    ((2 ^ 1092 - 1) / 1093 ^ 2) % 1093 = 487 := by
  have hmod : 2 ^ 1092 % 1093 ^ 3 = 581794064 := by
    calc
      2 ^ 1092 % 1093 ^ 3 = powMod 2 1092 (1093 ^ 3) := (powMod_eq_pow_mod _ _ _).symm
      _ = powMod 2 (1093 - 1) (1093 ^ 3) := by norm_num
      _ = 581794064 := residue_1093_mod_p3
  have hr : 581794064 % 1093 ^ 2 = 1 := by decide +kernel
  have hq := quotient_mod_of_cube_residue (p := 1093) (x := 2 ^ 1092)
    (r := 581794064) (by norm_num) hmod hr
  calc
    ((2 ^ 1092 - 1) / 1093 ^ 2) % 1093 =
        ((581794064 - 1) / 1093 ^ 2) % 1093 := hq
    _ = 487 := by decide +kernel

/-! ### p = 3511 -/

theorem residue_3511_mod_p2 : powMod 2 (3511 - 1) (3511 ^ 2) = 1 := by decide +kernel
theorem residue_3511_mod_p3 : powMod 2 (3511 - 1) (3511 ^ 3) = 628683172 := by decide +kernel

theorem quotient_3511_mod_p :
    ((2 ^ 3510 - 1) / 3511 ^ 2) % 3511 = 51 := by
  have hmod : 2 ^ 3510 % 3511 ^ 3 = 628683172 := by
    calc
      2 ^ 3510 % 3511 ^ 3 = powMod 2 3510 (3511 ^ 3) := (powMod_eq_pow_mod _ _ _).symm
      _ = powMod 2 (3511 - 1) (3511 ^ 3) := by norm_num
      _ = 628683172 := residue_3511_mod_p3
  have hr : 628683172 % 3511 ^ 2 = 1 := by decide +kernel
  have hq := quotient_mod_of_cube_residue (p := 3511) (x := 2 ^ 3510)
    (r := 628683172) (by norm_num) hmod hr
  calc
    ((2 ^ 3510 - 1) / 3511 ^ 2) % 3511 =
        ((628683172 - 1) / 3511 ^ 2) % 3511 := hq
    _ = 51 := by decide +kernel

end OeisA2326Finite
