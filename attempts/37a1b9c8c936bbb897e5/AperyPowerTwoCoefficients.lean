import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Data.Nat.Choose.Factorization
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace OeisA5258PowerTwo

def aperyCoeff (n k : ℕ) : ℕ := n.choose k ^ 2 * (n + k).choose k

/-- Every internal coefficient has a factor 2, for every n. -/
theorem aperyCoeff_even_of_pos {n k : ℕ} (hk : 0 < k) :
    2 ∣ aperyCoeff n k := by
  unfold aperyCoeff
  have hmul := Nat.choose_mul (n := n + k) (k := 2 * k) (s := k) (by omega)
  have hidentity : (n + k).choose (2 * k) * (2 * k).choose k =
      (n + k).choose k * n.choose k := by
    simpa [show n + k - k = n by omega, show 2 * k - k = k by omega] using hmul
  have hcentral : 2 ∣ (2 * k).choose k := by
    simpa [Nat.centralBinom] using Nat.two_dvd_centralBinom_of_one_le hk
  have hpair : 2 ∣ (n + k).choose k * n.choose k := by
    rw [← hidentity]
    exact dvd_mul_of_dvd_right hcentral _
  calc
    2 ∣ ((n + k).choose k * n.choose k) * n.choose k := dvd_mul_of_dvd_left hpair _
    _ = n.choose k ^ 2 * (n + k).choose k := by ring

theorem aperyCoeff_top (n : ℕ) : aperyCoeff n n = (2 * n).choose n := by
  simp [aperyCoeff, Nat.choose_self, two_mul]

theorem two_pow_add_self (r : ℕ) : 2 ^ r + 2 ^ r = 2 ^ (r + 1) := by
  calc
    2 ^ r + 2 ^ r = 2 * 2 ^ r := by rw [two_mul]
    _ = 2 ^ r * 2 := by omega
    _ = 2 ^ (r + 1) := by rw [pow_succ]

theorem aperyCoeff_top_two_pow (r : ℕ) :
    aperyCoeff (2 ^ r) (2 ^ r) = (2 ^ (r + 1)).choose (2 ^ r) := by
  rw [aperyCoeff_top, pow_succ, Nat.mul_comm 2 (2 ^ r)]

/-- For an internal index, the first binomial factor itself is even when n is a power of two. -/
theorem choose_two_pow_dvd {r k : ℕ} (hk0 : 0 < k) (hkn : k < 2 ^ r) :
    2 ∣ (2 ^ r).choose k :=
  Nat.Prime.dvd_choose_pow Nat.prime_two (by omega) (ne_of_lt hkn)

/-- The central binomial coefficient at a power-of-two midpoint has 2-adic valuation one. -/
theorem central_choose_two_pow_factorization (r : ℕ) :
    ((2 ^ (r + 1)).choose (2 ^ r)).factorization 2 = 1 := by
  have hle : 2 ^ r ≤ 2 ^ (r + 1) := by
    rw [pow_succ]
    nlinarith [Nat.zero_le (2 ^ r)]
  have hk0 : 2 ^ r ≠ 0 := by positivity
  rw [Nat.factorization_choose_prime_pow Nat.prime_two hle hk0]
  rw [Nat.factorization_pow_self Nat.prime_two]
  omega

theorem aperyCoeff_top_two_pow_factorization (r : ℕ) :
    (aperyCoeff (2 ^ r) (2 ^ r)).factorization 2 = 1 := by
  rw [aperyCoeff_top_two_pow]
  exact central_choose_two_pow_factorization r

end OeisA5258PowerTwo
