import Gacha.PrimePowerMultiplier
import Mathlib.Algebra.IsPrimePow
import Mathlib.Tactic

namespace MathGacha

/-- An even Fibonacci index above six cannot give a prime power. -/
theorem evenCompositeFibNotPrimePow {n : ℕ} (hn : 6 < n) (he : Even n) :
    ¬ IsPrimePow (Nat.fib n) := by
  obtain ⟨m, rfl⟩ := he
  have hm : 3 ≤ m := by omega
  intro hpow
  obtain ⟨q, e, hq, hepos, hfib⟩ := (isPrimePow_nat_iff _).mp hpow
  have hfib2m : Nat.fib (2*m) = q^e := by simpa [two_mul] using hfib.symm
  have hqdiv : q ∣ 2 := primePowFibMultiplier (by decide) hm hq hfib2m
  have hqeq : q = 2 := (Nat.dvd_prime_two_le Nat.prime_two hq.two_le).mp hqdiv
  have hfib2 : Nat.fib (2*m) = 2^e := by simpa [hqeq] using hfib2m
  have hEvenFib : 2 ∣ Nat.fib (2*m) := by rw [hfib2]; exact dvd_pow_self 2 hepos.ne'
  have h3div : 3 ∣ 2*m := by
    by_contra hnot
    have hgcdIdx : Nat.gcd (2*m) 3 = 1 := by
      have hdivg : Nat.gcd (2*m) 3 ∣ 3 := Nat.gcd_dvd_right _ _
      have hneq : Nat.gcd (2*m) 3 ≠ 3 := by
        intro hEq
        have : 3 ∣ 2*m := by simpa [hEq] using (Nat.gcd_dvd_left (2*m) 3)
        exact hnot this
      rcases (Nat.dvd_prime Nat.prime_three).mp hdivg with hOne | hThree
      · exact hOne
      · exact (hneq hThree).elim
    have htwoGcd : 2 ∣ Nat.gcd (Nat.fib (2*m)) (Nat.fib 3) :=
      Nat.dvd_gcd hEvenFib (by norm_num [Nat.fib])
    rw [← Nat.fib_gcd] at htwoGcd
    rw [hgcdIdx, Nat.fib_one] at htwoGcd
    norm_num at htwoGcd
  obtain ⟨t, ht⟩ := h3div
  have htEven : Even t := by
    apply even_iff_two_dvd.mpr
    have h2t : 2 ∣ 3*t := by rw [← ht]; exact dvd_mul_right 2 m
    exact (by decide : Nat.Coprime 2 3).dvd_of_dvd_mul_left h2t
  obtain ⟨u, hu⟩ := htEven
  have hn6 : 2*m = 6*u := by omega
  have hu2 : 2 ≤ u := by omega
  let s := Nat.minFac u
  have hs : s.Prime := Nat.minFac_prime (by omega : u ≠ 1)
  have hsdiv : s ∣ u := Nat.minFac_dvd u
  have hfibn : Nat.fib (6*u) = 2^e := by simpa [hn6] using hfib2
  by_cases hs2 : s = 2
  · have huEven : Even u := by
      obtain ⟨v, hv⟩ := hs2 ▸ hsdiv
      exact ⟨v, by omega⟩
    obtain ⟨v, hv⟩ := huEven
    have h4div : 4 ∣ 6*u := by refine ⟨3*v, ?_⟩; rw [hv]; ring
    have h3Fib : 3 ∣ Nat.fib (6*u) := by
      have hf4 : Nat.fib 4 = 3 := by norm_num [Nat.fib]
      rw [← hf4]
      exact Nat.fib_dvd 4 (6*u) h4div
    have h3pow : 3 ∣ 2^e := by simpa [hfibn] using h3Fib
    have h32 : 3 ∣ 2 := Nat.prime_three.dvd_of_dvd_pow h3pow
    norm_num at h32
  · by_cases hs3 : s = 3
    · have h9div : 9 ∣ 6*u := by
        obtain ⟨v, hv⟩ := hs3 ▸ hsdiv
        refine ⟨2*v, ?_⟩
        rw [hv]
        ring
      have h17Fib9 : 17 ∣ Nat.fib 9 := by norm_num [Nat.fib]
      have h17Fib : 17 ∣ Nat.fib (6*u) :=
        dvd_trans h17Fib9 (Nat.fib_dvd 9 (6*u) h9div)
      have h17pow : 17 ∣ 2^e := by simpa [hfibn] using h17Fib
      have h172 : 17 ∣ 2 := (by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17pow
      norm_num at h172
    · have hsge5 : 5 ≤ s := by
        have hsge2 := hs.two_le
        obtain ⟨j, hj⟩ := hs.odd_of_ne_two hs2
        omega
      have hsnot3 : ¬ s ∣ 3 := by
        intro hd
        rcases (Nat.dvd_prime Nat.prime_three).mp hd with hOne | hThree <;> omega
      have hcopIdx : Nat.Coprime s 3 := hs.coprime_iff_not_dvd.mpr hsnot3
      have hgcdIdx : Nat.gcd s 3 = 1 := hcopIdx.gcd_eq_one
      have hcopFib : Nat.Coprime (Nat.fib s) 2 := by
        change Nat.gcd (Nat.fib s) 2 = 1
        rw [show 2 = Nat.fib 3 by norm_num [Nat.fib], ← Nat.fib_gcd, hgcdIdx, Nat.fib_one]
      have hsFibLarge : 1 < Nat.fib s := by
        exact lt_of_lt_of_le (by omega : 1 < s) (Nat.le_fib_self hsge5)
      have hsIdx : s ∣ 6*u := dvd_mul_of_dvd_right hsdiv 6
      have hFibDiv : Nat.fib s ∣ 2^e := by
        have hFibDiv' : Nat.fib s ∣ Nat.fib (6*u) := Nat.fib_dvd s (6*u) hsIdx
        simpa [hfibn] using hFibDiv'
      let r := (Nat.fib s).minFac
      have hr : r.Prime := Nat.minFac_prime (by omega : Nat.fib s ≠ 1)
      have hrd : r ∣ Nat.fib s := Nat.minFac_dvd _
      have hrpow : r ∣ 2^e := dvd_trans hrd hFibDiv
      have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hrpow
      have hre : r = 2 := (Nat.dvd_prime_two_le Nat.prime_two hr.two_le).mp hr2
      have h2fib : 2 ∣ Nat.fib s := by simpa [hre] using hrd
      exact (Nat.prime_two.coprime_iff_not_dvd.mp hcopFib.symm) h2fib

end MathGacha
