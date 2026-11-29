import Gacha.WholeTerm
import Mathlib.Tactic

open ArithmeticFunction

namespace MathGacha

/-- A threshold for the Mangoldt weight detects exactly the powers of a single
prime whose exponent is at most K. -/
theorem mangoldtThresholdIffBoundedPrimePower {n : ℕ} (hn : 1 < n) (K : ℕ) :
    Real.log n < ((K:ℝ)+1) * vonMangoldt n ↔
      ∃ q e : ℕ, q.Prime ∧ 0 < e ∧ e ≤ K ∧ q^e = n := by
  have hlog : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  constructor
  · intro h
    have hpow : IsPrimePow n := by
      by_contra hnot
      rw [vonMangoldt_apply,if_neg hnot,mul_zero] at h
      linarith
    obtain ⟨q,e,hq,he,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hqlog : 0 < Real.log (q:ℝ) := Real.log_pos (by exact_mod_cast hq.one_lt)
    rw [vonMangoldt_apply_pow he.ne',vonMangoldt_apply_prime hq,Nat.cast_pow,Real.log_pow] at h
    have hlt := (mul_lt_mul_iff_left₀ hqlog).mp h
    refine ⟨q,e,hq,he,?_,rfl⟩
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hlt : e < K+1)
  · rintro ⟨q,e,hq,he,hle,rfl⟩
    rw [vonMangoldt_apply_pow he.ne',vonMangoldt_apply_prime hq,Nat.cast_pow,Real.log_pow]
    apply mul_lt_mul_of_pos_right _ (Real.log_pos (by exact_mod_cast hq.one_lt))
    exact_mod_cast (show e<K+1 by omega)

theorem nonsquarePrimeIffTripleMangoldt {n : ℕ} (hn : 1<n) (hs : ¬ IsSquare n) :
    n.Prime ↔ Real.log n < 3 * vonMangoldt n := by
  have h := mangoldtThresholdIffBoundedPrimePower hn 2
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, show (2:ℝ)+1 = 3 by norm_num] at h
  constructor
  · intro hp
    exact h.mpr ⟨n,1,hp,by decide,by decide,by simp⟩
  · intro H
    obtain ⟨q,e,hq,hpos,hbound,rfl⟩ := h.mp H
    have hcases : e=1 ∨ e=2 := by omega
    rcases hcases with rfl|rfl
    · simpa using hq
    · exact (hs ⟨q,sq q⟩).elim

end MathGacha
