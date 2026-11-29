import FranelFresh
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic

/-!
The order-two Franel numbers are central binomial coefficients. Their first
prime divisor occurs at index `(p+1)/2`; consequently a fresh prime at
index `n≥2` exists exactly when `2*n-1` is prime. This records the boundary
case explaining why the source conjecture assumes `r>2`; it is not a
counterexample to the stated source conjecture.
-/

namespace OeisA242174

theorem franel_two_eq_centralBinom (n : ℕ) :
    franel 2 n = Nat.centralBinom n := by
  simp [franel, Nat.sum_range_choose_sq, Nat.centralBinom_eq_two_mul_choose]

/-- A prime divisor of a binomial coefficient divides its top factorial. -/
theorem prime_dvd_choose_le {p N K : ℕ} (hp : p.Prime) (hK : K ≤ N)
    (hdiv : p ∣ N.choose K) : p ≤ N := by
  have hprod : p ∣ N.choose K * Nat.factorial K * Nat.factorial (N - K) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdiv _) _
  rw [Nat.choose_mul_factorial_mul_factorial hK] at hprod
  exact hp.dvd_factorial.mp hprod

/-- Below `p`, the central binomial coefficient is divisible by p exactly
from the first index where p fits into its top argument. -/
theorem prime_dvd_centralBinom_iff {p n : ℕ} (hp : p.Prime) (hnp : n < p) :
    p ∣ Nat.centralBinom n ↔ p ≤ 2 * n := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  constructor
  · exact prime_dvd_choose_le hp (by omega)
  · intro h
    exact hp.dvd_choose hnp (by omega) h

/-- If p is larger than `2*n`, it does not divide the central binomial
coefficient. -/
theorem not_prime_dvd_centralBinom_of_two_mul_lt {p n : ℕ}
    (hp : p.Prime) (h : 2 * n < p) : ¬ p ∣ Nat.centralBinom n := by
  intro hdiv
  have hchoose : p ∣ (2 * n).choose n := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using hdiv
  have htop : n ≤ 2 * n := by
    omega
  exact (not_le_of_gt h) (prime_dvd_choose_le hp htop hchoose)

/-- The first positive index whose central binomial coefficient is divisible
by a given prime p is `(p+1)/2`. -/
theorem centralBinom_first_prime_divisor (p : ℕ) (hp : p.Prime) :
    p ∣ Nat.centralBinom ((p + 1) / 2) ∧
      ∀ k, 1 ≤ k → k < (p + 1) / 2 → ¬ p ∣ Nat.centralBinom k := by
  let m : ℕ := (p + 1) / 2
  have hp2 : 2 ≤ p := hp.two_le
  have hm_lt : m < p := by dsimp [m]; omega
  have hp_le : p ≤ 2 * m := by dsimp [m]; omega
  have hfirstChoose : p ∣ (2 * m).choose m :=
    hp.dvd_choose (by omega) (by omega) hp_le
  have hfirst : p ∣ Nat.centralBinom m := by
    simpa [Nat.centralBinom_eq_two_mul_choose] using hfirstChoose
  refine ⟨hfirst, ?_⟩
  intro k hk1 hkm hdiv
  have hkm' : k < (p + 1) / 2 := by simpa [m] using hkm
  have htwo : 2 * k < p := by
    have hdiv := (Nat.lt_div_iff_mul_lt (by decide : 0 < 2)).mp hkm'
    simpa [Nat.mul_comm] using hdiv
  exact not_prime_dvd_centralBinom_of_two_mul_lt hp htwo hdiv

/-- A fresh prime in an order-two Franel term is equivalent to primality of
the preceding odd number. -/
theorem freshPrime_orderTwo_iff_prime {n : ℕ} (hn : 2 ≤ n) :
    (∃ p, FreshPrime 2 n p) ↔ Nat.Prime (2 * n - 1) := by
  constructor
  · rintro ⟨p, hp, hdiv, hprior⟩
    have hcentral : p ∣ Nat.centralBinom n := by
      simpa [franel_two_eq_centralBinom] using hdiv
    have hnp : n < p := by
      by_contra hnp
      have hple : p ≤ n := by omega
      let m : ℕ := (p + 1) / 2
      have hp2 : 2 ≤ p := hp.two_le
      have hmp : m < p := by dsimp [m]; omega
      have hmn : m < n := hmp.trans_le hple
      have hfirst := centralBinom_first_prime_divisor p hp
      have hmpos : 1 ≤ m := by
        dsimp [m]
        have hpos : 0 < (p + 1) / 2 := Nat.div_pos (by omega) (by decide)
        omega
      have hmdiv : p ∣ franel 2 m := by
        rw [franel_two_eq_centralBinom]
        exact hfirst.1
      exact hprior m hmpos hmn hmdiv
    have hupper : p ≤ 2 * n := (prime_dvd_centralBinom_iff hp hnp).mp hcentral
    have hprevious : ¬ p ∣ Nat.centralBinom (n - 1) := by
      intro hprev
      have hfranel : p ∣ franel 2 (n - 1) := by
        simpa [franel_two_eq_centralBinom] using hprev
      exact hprior (n - 1) (by omega) (by omega) hfranel
    have hlower : 2 * (n - 1) < p := by
      by_contra hnot
      have hle : p ≤ 2 * (n - 1) := by omega
      have hprev : p ∣ Nat.centralBinom (n - 1) :=
        (prime_dvd_centralBinom_iff hp (by omega)).mpr hle
      exact hprevious hprev
    have hpne2 : p ≠ 2 := by omega
    rcases hp.odd_of_ne_two hpne2 with ⟨j, hj⟩
    have hlow : 2 * n - 1 ≤ p := by omega
    have hneTop : p ≠ 2 * n := by
      intro heq
      rw [heq] at hj
      omega
    have heq : 2 * n - 1 = p := by omega
    rwa [heq]
  · intro hp
    let p : ℕ := 2 * n - 1
    have hnp : n < p := by dsimp [p]; omega
    have hupper : p ≤ 2 * n := by dsimp [p]; omega
    have hdiv : p ∣ Nat.centralBinom n :=
      (prime_dvd_centralBinom_iff hp hnp).mpr hupper
    refine ⟨p, hp, ?_, ?_⟩
    · simpa [franel_two_eq_centralBinom] using hdiv
    · intro k hk1 hkn hpriorDiv
      have htwo : 2 * k < p := by dsimp [p]; omega
      have hcentral : p ∣ Nat.centralBinom k := by
        simpa [franel_two_eq_centralBinom] using hpriorDiv
      exact not_prime_dvd_centralBinom_of_two_mul_lt hp htwo hcentral

/-- Thus order two has no fresh prime at the unbounded family of indices
`3*t+2`, t≥1. -/
theorem no_freshPrime_orderTwo_three_mul_add_two {t : ℕ} (ht : 1 ≤ t) :
    ¬ ∃ p, FreshPrime 2 (3 * t + 2) p := by
  intro h
  have hprime := (freshPrime_orderTwo_iff_prime (by omega)).mp h
  have hfactor : 2 * (3 * t + 2) - 1 = 3 * (2 * t + 1) := by omega
  rw [hfactor] at hprime
  exact (Nat.not_prime_mul (by norm_num) (by omega)) hprime

/-- The order-two failure occurs arbitrarily far out, so no eventual
fresh-prime statement can hold at `r=2`. -/
theorem arbitrarily_large_no_freshPrime_orderTwo (N : ℕ) :
    ∃ n, N ≤ n ∧ ¬ ∃ p, FreshPrime 2 n p := by
  refine ⟨3 * (N + 1) + 2, by omega, ?_⟩
  exact no_freshPrime_orderTwo_three_mul_add_two (by omega)

theorem primitive_orderTwo_iff_prime_predecessor {n : ℕ} (hn : 2 ≤ n) :
    primitivePrimeDivisorFranel 2 n ≠ 1 ↔ Nat.Prime (2 * n - 1) := by
  rw [primitive_ne_one_iff (by omega), freshPrime_orderTwo_iff_prime hn]

end OeisA242174
