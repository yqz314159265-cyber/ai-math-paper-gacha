import Mathlib.NumberTheory.PowModTotient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! A prime-square divisibility obstruction for prime-power exponents. -/

namespace AperyPrimePower

theorem prime_square_pow_primePower_mod_eq
    {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) :
    2 ^ (p ^ r) % p ^ 2 = 2 ^ p % p ^ 2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨q, hq⟩ := Nat.sub_one_dvd_pow_sub_one p t
  have hpos : 0 < p ^ t := pow_pos hp.pos _
  have hpow : p ^ t = 1 + (p - 1) * q := by omega
  have hexp : p ^ (t + 1) = p + q * (p * (p - 1)) := by
    rw [pow_succ, hpow]
    ring
  have htot : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    simp
  have hcop : Nat.Coprime 2 (p ^ 2) :=
    Nat.coprime_two_left.mpr hodd.pow
  have hn : 1 < p ^ 2 := by nlinarith [hp.two_le]
  rw [hexp]
  simpa [htot] using
    (Nat.pow_add_mul_totient_mod_eq (x := 2) (k := p) (l := q) (n := p ^ 2)
      hn hcop)

theorem no_prime_square_divisor_at_primePower
    {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r)
    (hbase : ¬ p ^ 2 ∣ 2 ^ p - 2) :
    ¬ p ^ 2 ∣ 2 ^ (p ^ r) - 2 := by
  intro hdiv
  have h2le : 2 ≤ 2 ^ (p ^ r) := by
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p ^ r from pow_pos hp.pos _)
    simpa using hle
  have hpowMod : 2 ^ (p ^ r) ≡ 2 [MOD p ^ 2] := by
    have h := (Nat.modEq_iff_dvd' (a := 2) (b := 2 ^ (p ^ r)) (n := p ^ 2) h2le).2 hdiv
    exact h.symm
  have hperiod := prime_square_pow_primePower_mod_eq hp hodd hr
  have hbaseMod : 2 ^ p ≡ 2 [MOD p ^ 2] := hperiod.symm.trans hpowMod
  have h2leBase : 2 ≤ 2 ^ p := by
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ p from hp.pos)
    simpa using hle
  have hbaseDiv : p ^ 2 ∣ 2 ^ p - 2 :=
    (Nat.modEq_iff_dvd' (a := 2) (b := 2 ^ p) (n := p ^ 2) h2leBase).mp
      hbaseMod.symm
  exact hbase hbaseDiv

end AperyPrimePower
