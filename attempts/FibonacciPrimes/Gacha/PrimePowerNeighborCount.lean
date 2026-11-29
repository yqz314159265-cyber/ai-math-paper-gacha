import Gacha.DicksonSieve
import Gacha.OddFibSquares
import Gacha.Sieve
import Mathlib.Data.Nat.Prime.Pow

namespace MathGacha

/-- Every composite prime power at a prime index would give a prime whose cube
divides the Fibonacci term at its quadratic-character neighbor. -/
theorem primePowerFibCubeNeighbor {p : ℕ} (hp : p.Prime) (h5 : 5 < p)
    (hpow : IsPrimePow (Nat.fib p)) (hc : ¬ (Nat.fib p).Prime) :
    let q := (Nat.fib p).minFac
    q.Prime ∧ 2*p ≤ q+1 ∧ q^3 ≤ Nat.fib p ∧ q^3 ∣ Nat.fib (neighborIndex q) := by
  obtain ⟨q,e,hq,he,hval⟩ := (isPrimePow_nat_iff _).mp hpow
  have hbase : (Nat.fib p).minFac = q := by rw [← hval,hq.pow_minFac he.ne']
  dsimp only
  rw [hbase]
  have he3 : 3 ≤ e := by
    by_contra! hlt
    have hsmall : e=1 ∨ e=2 := by omega
    rcases hsmall with rfl|rfl
    · exact hc (by simpa only [← hval,pow_one] using hq)
    · exact (oddIndexFibNotSquare p (hp.odd_of_ne_two (by omega)) (by omega))
        ⟨q,hval.symm.trans (sq q)⟩
  have hd : q ∣ Nat.fib p := hval ▸ dvd_pow_self q he.ne'
  have hlinear := fibLeastFactorLinearBound hp h5 hq hd
  have hstep : p ∣ neighborIndex q :=
    indexDividesFromCommonFactor hp hq.one_lt hd (primeDvdNeighborFib hq (by omega))
  have hcube : q^3 ∣ Nat.fib p := hval ▸ pow_dvd_pow q he3
  have hpos : 0 < Nat.fib p := Nat.fib_pos.mpr hp.pos
  exact ⟨hq,hlinear,Nat.le_of_dvd hpos hcube,hcube.trans (Nat.fib_dvd _ _ hstep)⟩

/-- Distinct exceptional indices have distinct base primes. The bound for a
finite prefix involves only the cubic divisibility test through the cube root
of F_X. -/
theorem primePowerFibExceptionalCount (X : ℕ) :
    ((Finset.Icc 6 X).filter (fun p => p.Prime ∧ IsPrimePow (Nat.fib p) ∧
      ¬ (Nat.fib p).Prime)).card ≤
    ((Finset.Icc 7 (Nat.fib X)).filter (fun q => q.Prime ∧ q^3 ≤ Nat.fib X ∧
      q^3 ∣ Nat.fib (neighborIndex q))).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p : ℕ => (Nat.fib p).minFac)
  · intro p hp
    obtain ⟨hI,hprime,hpow,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨h6,hX⟩ := Finset.mem_Icc.mp hI
    obtain ⟨hq,hl,hc3,hd⟩ := primePowerFibCubeNeighbor hprime (by omega) hpow hc
    have hFib := Nat.fib_mono hX
    have hm := Nat.minFac_le (n:=Nat.fib p) (Nat.fib_pos.mpr hprime.pos)
    change (Nat.fib p).minFac ∈ _
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hm.trans hFib⟩,
      hq,hc3.trans hFib,hd⟩
  · intro p hp t ht heq
    obtain ⟨hI,hp,_,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,ht,_,_⟩ := Finset.mem_filter.mp ht
    change (Nat.fib p).minFac = (Nat.fib t).minFac at heq
    by_contra hne
    have hc := (fib_prime_indices_coprime hp ht hne).gcd_eq_one
    have hd := Nat.dvd_gcd (Nat.minFac_dvd (Nat.fib p))
      (show (Nat.fib p).minFac ∣ Nat.fib t from by rw [heq]; exact Nat.minFac_dvd _)
    rw [hc] at hd
    have hb : 1 < Nat.fib p :=
      lt_of_lt_of_le (by decide : 1 < Nat.fib 3) (Nat.fib_mono (by have := (Finset.mem_Icc.mp hI).1; omega))
    exact (Nat.minFac_prime (by omega : Nat.fib p ≠ 1)).not_dvd_one hd

end MathGacha
