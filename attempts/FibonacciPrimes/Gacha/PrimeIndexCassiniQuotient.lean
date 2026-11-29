import Gacha.BranchParity
import Gacha.SharpRank
import Gacha.HalfLucas
import Mathlib.Tactic

namespace MathGacha

private theorem cassini_first_order {p x m s : ℤ} (hs : s ^ 2 = 1)
    (hx : p ∣ x - s) (hm : p ∣ m) (hc : x ^ 2 = 1 + s * x * m + m ^ 2) :
    p ^ 2 ∣ 2 * s * (x - s) - m := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hm
  have hxa : x = s + p * a := by linarith
  refine ⟨s*a*b + b^2 - a^2, ?_⟩
  rw [hxa, hb] at hc ⊢
  linear_combination hc + (p*b-1)*hs

/-- Cassini lifts the prime-index sign to a congruence modulo the index squared.
The neighboring term measures its first correction in either residue branch. -/
theorem primeIndexCassiniQuotient {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    let inert := p % 5 = 2 ∨ p % 5 = 3
    let s : ℤ := if inert then -1 else 1
    let m := Nat.fib (if inert then p+1 else p-1)
    (p : ℤ)^2 ∣ 2*s*((Nat.fib p : ℤ)-s) - (m : ℤ) := by
  dsimp only
  let : Fact p.Prime := ⟨hp⟩
  have hcases := fib_prime_index_eq_one_or_neg_one hp (by omega) (by omega)
  have hneg := fibResidueNegativeIff hp hp5
  have hm := primeDvdNeighborFib hp hp5
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
  have hpk : p = 2*k+1 := by omega
  have hcNat : (Nat.fib p)^2 = Nat.fib (p-1)*Nat.fib (p+1)+1 := by
    simpa only [hpk, show 2*k+1-1=2*k by omega, show 2*k+1+1=2*k+2 by omega] using
      evenCassini k
  have hc : (Nat.fib p : ℤ)^2 = (Nat.fib (p-1) : ℤ)*(Nat.fib (p+1) : ℤ)+1 := by
    exact_mod_cast hcNat
  have hrecNat : Nat.fib (p+1) = Nat.fib (p-1) + Nat.fib p := by
    have h := Nat.fib_add_two (n := p-1)
    simpa only [show p-1+2=p+1 by omega, show p-1+1=p by omega, Nat.add_comm] using h
  have hrec : (Nat.fib (p+1) : ℤ) = (Nat.fib (p-1) : ℤ)+(Nat.fib p : ℤ) := by
    exact_mod_cast hrecNat
  by_cases hi : p%5=2 ∨ p%5=3
  · simp only [if_pos hi] at hm ⊢
    apply cassini_first_order (by norm_num : (-1 : ℤ)^2=1)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [hneg.mpr hi]
      ring
    · exact_mod_cast hm
    · rw [hrec] at hc ⊢
      nlinarith
  · simp only [if_neg hi] at hm ⊢
    have hpos := hcases.resolve_right (fun h => hi (hneg.mp h))
    apply cassini_first_order (by norm_num : (1 : ℤ)^2=1)
    · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      push_cast
      rw [hpos]
      ring
    · exact_mod_cast hm
    · rw [hrec] at hc
      nlinarith

end MathGacha
