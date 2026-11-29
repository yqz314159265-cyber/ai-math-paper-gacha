import FranelFresh
import FranelLucas

namespace OeisA242174

/-- A prime cannot make its first appearance at its own index or later. -/
theorem fresh_prime_gt_index {r n p : ℕ} (hr : 0 < r) (hf : FreshPrime r n p) :
    n < p :=
  index_lt_fresh_prime_of_digit_congruence hf (franel_modEq_lucas hf.1 hr)

/-- The first positive row divisible by p, if any, is one of the first p-1 rows.
Thus scanning those rows completely settles membership for a fixed prime. -/
theorem occurs_iff_occurs_below_prime {r p : ℕ} (hr : 0 < r) (hp : p.Prime) :
    (∃ n : ℕ, 0 < n ∧ p ∣ franel r n) ↔
      ∃ n : ℕ, 0 < n ∧ n < p ∧ p ∣ franel r n := by
  classical
  constructor
  · intro h
    let m := Nat.find h
    have hm : 0 < m ∧ p ∣ franel r m := Nat.find_spec h
    have hfresh : FreshPrime r m p := by
      refine ⟨hp, hm.2, ?_⟩
      intro k hk hkm hpk
      have hle : m ≤ k := Nat.find_min' h ⟨hk, hpk⟩
      omega
    exact ⟨m, hm.1, fresh_prime_gt_index hr hfresh, hm.2⟩
  · rintro ⟨m, hm, _, hdvd⟩
    exact ⟨m, hm, hdvd⟩

/-- The original filtered-list question is equivalent to asking for a
new prime strictly above the row index. -/
theorem primitive_ne_one_iff_large_fresh {r n : ℕ} (hr : 0 < r) (hn : 0 < n) :
    primitivePrimeDivisorFranel r n ≠ 1 ↔ ∃ p, n < p ∧ FreshPrime r n p := by
  rw [primitive_ne_one_iff hn]
  constructor
  · rintro ⟨p, hf⟩
    exact ⟨p, fresh_prime_gt_index hr hf, hf⟩
  · rintro ⟨p, _, hf⟩
    exact ⟨p, hf⟩

end OeisA242174
