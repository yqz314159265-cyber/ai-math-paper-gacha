import Gacha.DicksonTests
import Mathlib.Tactic

namespace MathGacha

/-! The table packages `divisorMultiplierResidues` modulo lcm(4,5)=20.
It is a necessary condition for a prime divisor, not a sufficient one. -/

private theorem posMultiplierMod20 {p k : ℕ}
    (hpCases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (hk4 : k % 4 = 0) (hkp : (k * p) % 5 = 0 ∨ (k * p) % 5 = 3) :
    (p % 5 = 1 ∧ (k % 20 = 0 ∨ k % 20 = 8)) ∨
    (p % 5 = 2 ∧ (k % 20 = 0 ∨ k % 20 = 4)) ∨
    (p % 5 = 3 ∧ (k % 20 = 0 ∨ k % 20 = 16)) ∨
    (p % 5 = 4 ∧ (k % 20 = 0 ∨ k % 20 = 12)) := by
  have table : ∀ (x : Fin 5) (y : Fin 20),
      (x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) →
      y.val % 4 = 0 → ((y.val * x.val) % 5 = 0 ∨ (y.val * x.val) % 5 = 3) →
      (x.val = 1 ∧ (y.val = 0 ∨ y.val = 8)) ∨
    (x.val = 2 ∧ (y.val = 0 ∨ y.val = 4)) ∨
    (x.val = 3 ∧ (y.val = 0 ∨ y.val = 16)) ∨
    (x.val = 4 ∧ (y.val = 0 ∨ y.val = 12)) := by decide +kernel
  have hkmod5 := Nat.mod_mod_of_dvd k (by decide : 5 ∣ 20)
  have hkmod4 := Nat.mod_mod_of_dvd k (by decide : 4 ∣ 20)
  have hprod : ((k % 20) * (p % 5)) % 5 = (k * p) % 5 := by
    rw [Nat.mul_mod (k % 20) (p % 5), hkmod5, Nat.mod_mod, ← Nat.mul_mod]
  exact table ⟨p % 5, Nat.mod_lt _ (by decide)⟩ ⟨k % 20, Nat.mod_lt _ (by decide)⟩
    hpCases (hkmod4.trans hk4) (by simpa only [hprod] using hkp)

private theorem negMultiplierMod20 {p k : ℕ}
    (hpCases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4)
    (hk4 : k % 4 = 2) (hkp : (k * p) % 5 = 3 ∨ (k * p) % 5 = 4) :
    (p % 5 = 1 ∧ (k % 20 = 14 ∨ k % 20 = 18)) ∨
    (p % 5 = 2 ∧ (k % 20 = 2 ∨ k % 20 = 14)) ∨
    (p % 5 = 3 ∧ (k % 20 = 6 ∨ k % 20 = 18)) ∨
    (p % 5 = 4 ∧ (k % 20 = 2 ∨ k % 20 = 6)) := by
  have table : ∀ (x : Fin 5) (y : Fin 20),
      (x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4) →
      y.val % 4 = 2 → ((y.val * x.val) % 5 = 3 ∨ (y.val * x.val) % 5 = 4) →
      (x.val = 1 ∧ (y.val = 14 ∨ y.val = 18)) ∨
    (x.val = 2 ∧ (y.val = 2 ∨ y.val = 14)) ∨
    (x.val = 3 ∧ (y.val = 6 ∨ y.val = 18)) ∨
    (x.val = 4 ∧ (y.val = 2 ∨ y.val = 6)) := by decide +kernel
  have hkmod5 := Nat.mod_mod_of_dvd k (by decide : 5 ∣ 20)
  have hkmod4 := Nat.mod_mod_of_dvd k (by decide : 4 ∣ 20)
  have hprod : ((k % 20) * (p % 5)) % 5 = (k * p) % 5 := by
    rw [Nat.mul_mod (k % 20) (p % 5), hkmod5, Nat.mod_mod, ← Nat.mul_mod]
  exact table ⟨p % 5, Nat.mod_lt _ (by decide)⟩ ⟨k % 20, Nat.mod_lt _ (by decide)⟩
    hpCases (hkmod4.trans hk4) (by simpa only [hprod] using hkp)

/-- Complete mod-20 multiplier classification for a prime factor of F_p. -/
theorem primeFibFactorMultiplierMod20 {p q k : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hq5 : 5 < q) (hdiv : q ∣ Nat.fib p)
    (hk : k * p = neighborIndex q) :
    (q = k * p + 1 ∧
      ((p % 5 = 1 ∧ (k % 20 = 0 ∨ k % 20 = 8)) ∨
       (p % 5 = 2 ∧ (k % 20 = 0 ∨ k % 20 = 4)) ∨
       (p % 5 = 3 ∧ (k % 20 = 0 ∨ k % 20 = 16)) ∨
       (p % 5 = 4 ∧ (k % 20 = 0 ∨ k % 20 = 12)))) ∨
    (q + 1 = k * p ∧
      ((p % 5 = 1 ∧ (k % 20 = 14 ∨ k % 20 = 18)) ∨
       (p % 5 = 2 ∧ (k % 20 = 2 ∨ k % 20 = 14)) ∨
       (p % 5 = 3 ∧ (k % 20 = 6 ∨ k % 20 = 18)) ∨
       (p % 5 = 4 ∧ (k % 20 = 2 ∨ k % 20 = 6)))) := by
  have hpmod0 : p % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with hone | heq <;> omega
  have hpCases : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    have hlt := Nat.mod_lt p (by norm_num : 0 < 5)
    omega
  rcases divisorMultiplierResidues hp hp5 hq hq5 hdiv hk with
    ⟨hshape, hk4, hkp⟩ | ⟨hshape, hk4, hkp⟩
  · exact Or.inl ⟨hshape, posMultiplierMod20 hpCases hk4 hkp⟩
  · exact Or.inr ⟨hshape, negMultiplierMod20 hpCases hk4 hkp⟩

theorem prime_89 : Nat.Prime 89 := by norm_num

theorem prime_1069 : Nat.Prime 1069 := by norm_num

/-- A fast-doubling certificate: 1069 really divides F_89. -/
theorem oneThousandSixtyNine_dvd_fib89 : 1069 ∣ Nat.fib 89 := by
  have hfast : 1069 ∣ Nat.fastFib 89 := by decide +kernel
  rwa [Nat.fastFib_eq] at hfast

/-- The nearby-looking divisor 89 itself does not divide F_89. -/
theorem not_89_dvd_fib89 : ¬ 89 ∣ Nat.fib 89 := by
  intro hd
  have hmod : Nat.fib 89 % 89 = 0 := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [← Nat.fastFib_eq] at hmod
  have hval : Nat.fastFib 89 % 89 = 1 := by decide +kernel
  rw [hval] at hmod
  omega

theorem fib89_factor_multiplier_example :
    1069 = 12 * 89 + 1 ∧ 89 % 5 = 4 ∧ 12 % 20 = 12 := by norm_num

end MathGacha
