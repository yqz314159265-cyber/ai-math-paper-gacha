import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic

/-!
At n = p - 1, every positive-degree coefficient of the original Apéry
polynomial is divisible by p, and its leading coefficient has p-adic
valuation one. After reversal the leading coefficient becomes the constant term.
-/

namespace OeisA5258PrimeMinusOne

/-- The reciprocal Apéry factor `choose (p - 1 + k) k` is divisible by p. -/
theorem prime_dvd_choose_p_sub_one_add {p k : ℕ} (hp : Nat.Prime p)
    (hk0 : 0 < k) (hkp : k < p) :
    p ∣ Nat.choose (p - 1 + k) k := by
  exact hp.dvd_choose hkp (by omega) (by omega)

/-- The central binomial coefficient at degree `p - 1` has p-valuation one. -/
theorem central_choose_factorization_eq_one {p : ℕ} (hp : Nat.Prime p) :
    (Nat.choose (2 * p - 2) (p - 1)).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hkn : p - 1 ≤ 2 * p - 2 := by omega
  have hbound : 2 * p - 2 < p ^ 2 := by
    calc
      2 * p - 2 < 2 * p := by omega
      _ ≤ p * p := by
        simpa [Nat.mul_comm] using Nat.mul_le_mul_left p hp.two_le
      _ = p ^ 2 := by ring
  have hlog : Nat.log p (2 * p - 2) < 2 :=
    Nat.log_lt_of_lt_pow (by omega) hbound
  have hmod : (p - 1) % p = p - 1 := Nat.mod_eq_of_lt (by omega)
  have hsub : 2 * p - 2 - (p - 1) = p - 1 := by omega
  have hfilter :
      {i ∈ Finset.Ico 1 2 |
        p ^ i ≤ (p - 1) % p ^ i + (2 * p - 2 - (p - 1)) % p ^ i} = {1} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, _⟩
      omega
    · intro hi
      subst i
      refine ⟨by norm_num, ?_⟩
      rw [Nat.pow_one, hsub, hmod]
      omega
  rw [Nat.factorization_choose hp hkn hlog, hfilter]
  simp

/-- The preceding factorization value is exactly the natural p-adic valuation. -/
theorem central_choose_padicValNat_eq_one {p : ℕ} (hp : Nat.Prime p) :
    padicValNat p (Nat.choose (2 * p - 2) (p - 1)) = 1 := by
  rw [← Nat.factorization_def _ hp]
  exact central_choose_factorization_eq_one hp

end OeisA5258PrimeMinusOne
