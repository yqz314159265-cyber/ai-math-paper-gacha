import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.BigOperators.ModEq

/-!
For a prime power `m = p^r`, every interior coefficient
`m.choose k` is divisible by `p`.  Squaring makes every interior summand
divisible by `p^2`; the two endpoint summands are both `1`.  Vandermonde's
identity therefore gives the central-binomial congruence below.

-/

namespace AperyCentral

theorem choose_primePow_interior_sq_modEq_zero
    {p r k : ℕ} (hp : p.Prime)
    (hk : k < p ^ r) (hk0 : k ≠ 0) :
    (Nat.choose (p ^ r) k) ^ 2 ≡ 0 [MOD p ^ 2] := by
  have hkp : k ≠ p ^ r := by omega
  have hchoose : p ∣ Nat.choose (p ^ r) k := hp.dvd_choose_pow hk0 hkp
  apply Nat.modEq_zero_iff_dvd.mpr
  simpa [pow_two] using Nat.mul_dvd_mul hchoose hchoose

theorem centralBinom_primePow_modEq_two
    {p r : ℕ} (hp : p.Prime) :
    Nat.choose (2 * p ^ r) (p ^ r) ≡ 2 [MOD p ^ 2] := by
  have hpos : 0 < p ^ r := pow_pos hp.pos _
  have hmid : (∑ k ∈ Finset.range (p ^ r), ((p ^ r).choose k) ^ 2) ≡
      ((p ^ r).choose 0) ^ 2 [MOD p ^ 2] := by
    apply Nat.sum_modEq_single
    · intro h
      exact False.elim (h (Finset.mem_range.mpr hpos))
    · intro k hk hne
      exact choose_primePow_interior_sq_modEq_zero hp (Finset.mem_range.mp hk) hne
  rw [← Nat.sum_range_choose_sq, Finset.sum_range_succ]
  have hs := hmid.add (Nat.ModEq.refl (n := p ^ 2) 1)
  norm_num at hs ⊢
  exact hs

end AperyCentral
