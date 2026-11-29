import Gacha.PrimePowerMultiplier
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic

namespace MathGacha

/-- An odd composite index greater than six always gives a term with at least
two distinct prime divisors. -/
theorem oddCompositeFibNotPrimePow {n : ℕ} (hn : 6 < n) (ho : Odd n)
    (hc : ¬ n.Prime) : ¬ IsPrimePow (Nat.fib n) := by
  intro hpow
  obtain ⟨q,e,hq,_,hf⟩ := (isPrimePow_nat_iff _).mp hpow
  obtain ⟨p,hp,⟨m,rfl⟩⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  obtain ⟨j,hj⟩ := ho
  have hp3 : 3 ≤ p := by
    have h := hp.two_le
    by_contra! ht
    have he : p=2 := by omega
    rw [he] at hj
    omega
  have hm3 : 3 ≤ m := by
    by_contra! h
    interval_cases m
    · simp at hn
    · exact hc (by simpa using hp)
    · omega
  have hqp := primePowFibMultiplier hp.two_le hm3 hq hf.symm
  have heq : q=p := ((Nat.dvd_prime hp).mp hqp).resolve_left hq.ne_one
  subst q
  have hbase (a) (ha : 3 ≤ a) (hd : a ∣ p*m) : p ∣ Nat.fib a := by
    apply primeBaseDvdDivisor hp (lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono ha))
    rw [hf]
    exact Nat.fib_dvd _ _ hd
  have hself := hbase p hp3 (dvd_mul_right _ _)
  have hp5 : p = 5 := by
    by_contra h
    by_cases hlarge : 5 < p
    · have := fibLeastFactorLinearBound hp hlarge hp hself
      omega
    · have hcases : p=3 ∨ p=4 := by omega
      rcases hcases with rfl|rfl
      · exact (by decide : ¬3 ∣ Nat.fib 3) hself
      · exact (by decide : ¬Nat.Prime 4) hp
  subst p
  have h5m := indexDividesFromCommonFactor (by decide : Nat.Prime 5) (by decide : 1 < 5)
    (by decide : 5 ∣ Nat.fib 5) (hbase m hm3 (dvd_mul_left _ _))
  have h25 : 25 ∣ 5*m := by simpa using Nat.mul_dvd_mul_left 5 h5m
  have hbad : 3001 ∣ 5^e := by
    rw [hf]
    exact (by decide +kernel : 3001 ∣ Nat.fib 25).trans (Nat.fib_dvd _ _ h25)
  exact (by decide : ¬5 ∣ 3001) (primeBaseDvdDivisor (by decide) (by decide) hbad)

end MathGacha
