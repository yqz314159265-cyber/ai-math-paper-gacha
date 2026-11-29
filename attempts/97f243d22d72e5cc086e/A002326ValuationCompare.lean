import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

namespace OeisA2326Compare

private theorem pow_two_sub_one_nonzero {r : ℕ} (hr : 0 < r) : 2 ^ r - 1 ≠ 0 := by
  have hx : 1 < 2 ^ r := Nat.one_lt_pow (Nat.ne_of_gt hr) (by decide)
  omega

/-- LTE for an arbitrary positive multiple of a base exponent giving residue one. -/
theorem valuation_at_multiple {p r k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hr : 0 < r) (hk : 0 < k) (hbase : p ∣ 2 ^ r - 1) :
    padicValNat p (2 ^ (r*k) - 1) = padicValNat p (2 ^ r - 1) + padicValNat p k := by
  let : Fact p.Prime := ⟨hp⟩
  have hlt : 1 < 2 ^ r := Nat.one_lt_pow (Nat.ne_of_gt hr) (by decide)
  have hcop : ¬p ∣ 2 ^ r := fun h => ho ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow h))
  simpa only [pow_mul, one_pow] using
    (padicValNat.pow_sub_pow (p := p) (x := 2^r) (y := 1) (n := k)
      (hp.odd_of_ne_two ho) hlt hbase hcop (Nat.ne_of_gt hk))

/-- Passing from an order divisor r to the Fermat exponent preserves the
entire p-adic valuation, since their index is strictly smaller than p. -/
theorem valuation_at_fermatExponent {p r : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hr : 0 < r) (hrd : r ∣ p-1) (hbase : p ∣ 2^r-1) :
    padicValNat p (2 ^ (p-1) - 1) = padicValNat p (2 ^ r - 1) := by
  obtain ⟨k, he⟩ := hrd
  have hp1 := hp.one_lt
  have hk : 0 < k := by
    by_contra! hk
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.mul_zero] at he
    omega
  have hkLt : k < p := by
    have hle : k ≤ r*k := Nat.le_mul_of_pos_left k hr
    omega
  have hn : ¬p ∣ k := fun h => (Nat.not_le_of_lt hkLt) (Nat.le_of_dvd hk h)
  rw [he, valuation_at_multiple hp ho hr hk hbase, padicValNat.eq_zero_of_not_dvd hn,
    Nat.add_zero]

/-- If r already works mod p but fails mod p², multiplying r by p raises
the valuation to exactly two, so the resulting exponent still fails mod p³. -/
theorem first_lift_has_exact_valuation_two {p r : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hr : 0 < r) (hbase : p ∣ 2^r-1) (hbad : ¬ p^2 ∣ 2^r-1) :
    padicValNat p (2^(p*r)-1) = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  have hn := pow_two_sub_one_nonzero hr
  have hl : 1 ≤ padicValNat p (2^r-1) :=
    (padicValNat_dvd_iff_le hn).mp (by simpa using hbase : p^1 ∣ 2^r-1)
  have hu : ¬2 ≤ padicValNat p (2^r-1) := fun h => hbad ((padicValNat_dvd_iff_le hn).mpr h)
  rw [Nat.mul_comm p r, valuation_at_multiple hp ho hr hp.pos hbase, padicValNat.self hp.one_lt]
  omega

/-- Concrete form used by the cube-order dichotomy. -/
theorem cube_obstruction_transfers {p r d : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hr : 0 < r) (hrd : r ∣ p-1) (hbase : p ∣ 2^r-1)
    (hd : if p^2 ∣ 2^r-1 then d = r else d = p*r) :
    p^3 ∣ 2^d-1 ↔ p^3 ∣ 2^(p-1)-1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hp1 := hp.one_lt
  have hs := valuation_at_fermatExponent hp ho hr hrd hbase
  have hF : 2^(p-1)-1 ≠ 0 := pow_two_sub_one_nonzero (by omega)
  rw [padicValNat_dvd_iff_le hF, hs]
  split_ifs at hd with hsq
  · rw [hd, padicValNat_dvd_iff_le (pow_two_sub_one_nonzero hr)]
  · have hexact := first_lift_has_exact_valuation_two hp ho hr hbase hsq
    rw [hd, padicValNat_dvd_iff_le (pow_two_sub_one_nonzero (Nat.mul_pos hp.pos hr)), hexact]
    have hu : ¬2 ≤ padicValNat p (2^r-1) :=
      fun h => hsq ((padicValNat_dvd_iff_le (pow_two_sub_one_nonzero hr)).mpr h)
    omega

end OeisA2326Compare
