import Gacha.FactorLift

namespace MathGacha

/-- Every nontrivial divisor of a prime power contains its base prime. -/
theorem primeBaseDvdDivisor {d q e : ℕ} (hq : q.Prime) (hd : 1 < d)
    (h : d ∣ q^e) : q ∣ d := by
  have hp := Nat.minFac_prime (show d ≠ 1 by omega)
  have hbase : d.minFac ∣ q := hp.dvd_of_dvd_pow ((Nat.minFac_dvd d).trans h)
  have heq : d.minFac = q := (Nat.dvd_prime hq).mp hbase |>.resolve_left hp.ne_one
  simpa [← heq] using Nat.minFac_dvd d

/-- If a proper Fibonacci multiple is a power of one prime, the multiplier
must supply an additional copy of that prime. -/
theorem primePowFibMultiplier {k m : ℕ} (hk : 2 ≤ k) (hm : 3 ≤ m)
    {q e : ℕ} (hq : q.Prime) (hpow : Nat.fib (k*m) = q^e) : q ∣ k := by
  have hmF : 1 < Nat.fib m :=
    lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono hm)
  have hd : Nat.fib m ∣ Nat.fib (k*m) := Nat.fib_dvd _ _ (dvd_mul_left _ _)
  have hbase := primeBaseDvdDivisor hq hmF (hpow ▸ hd)
  by_contra hnot
  have hlarge : q^e ∣ Nat.fib m :=
    (fibPrimePowerAtMultiple (by omega : 0 < m) hq hbase hnot).mp (hpow ▸ dvd_refl _)
  have hlt : Nat.fib m < Nat.fib (k*m) :=
    (Nat.fib_lt_fib (by omega : 2 ≤ m)).2 (by nlinarith)
  rw [hpow] at hlt
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by omega) hlarge)

end MathGacha
