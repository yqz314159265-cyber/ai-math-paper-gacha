import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace MathGacha

/-- Every odd index at least three has one of its two neighboring even
indices equal to a positive power of two times an odd number. -/
theorem odd_index_dyadic_neighbor (n : ℕ) (hn : Odd n) (hn3 : 3 ≤ n) :
    ∃ e t : ℕ, 1 ≤ e ∧ Odd t ∧
      (n = 2 * (2 ^ e) * t + 1 ∨ n + 1 = 2 * (2 ^ e) * t) := by
  rcases hn with ⟨a, ha⟩
  have hmod : n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases hmod with hmod | hmod
  · let m := n / 2
    have hn1 : n = 2 * (n / 2) + 1 := by omega
    have hmeven : Even m := by
      apply even_iff_two_dvd.mpr
      refine ⟨n / 4, ?_⟩
      omega
    obtain ⟨k, t, ht, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by
      dsimp [m]
      omega)
    have hk : 1 ≤ k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hm, hk0] at hmeven
      simp only [pow_zero, one_mul] at hmeven
      exact (Nat.not_even_iff_odd.2 ht) hmeven
    refine ⟨k, t, hk, ht, Or.inl ?_⟩
    rw [hn1]
    change 2 * m + 1 = 2 * (2 ^ k) * t + 1
    rw [hm]
    ring
  · let m := (n + 1) / 2
    have hn1 : n + 1 = 2 * m := by dsimp [m]; omega
    have hmeven : Even m := by
      apply even_iff_two_dvd.mpr
      refine ⟨(n + 1) / 4, ?_⟩
      omega
    obtain ⟨k, t, ht, hm⟩ := Nat.exists_eq_two_pow_mul_odd (show m ≠ 0 by
      dsimp [m]
      omega)
    have hk : 1 ≤ k := by
      by_contra hk
      have hk0 : k = 0 := by omega
      rw [hm, hk0] at hmeven
      simp only [pow_zero, one_mul] at hmeven
      exact (Nat.not_even_iff_odd.2 ht) hmeven
    refine ⟨k, t, hk, ht, Or.inr ?_⟩
    rw [hn1, hm]
    ring

end MathGacha
