import FranelFresh
import Mathlib.Data.Nat.Choose.Sum

namespace OeisA242174

theorem franel_zero_order (n : ℕ) : franel 0 n = n+1 := by simp [franel]

theorem franel_one_order (n : ℕ) : franel 1 n = 2^n := by
  simpa [franel] using Nat.sum_range_choose n

/-- At order zero the terms are consecutive integers starting at two.
A prime can first appear only at the row where the term equals that prime. -/
theorem fresh_prime_zero_iff {p n : ℕ} (_hn : 0 < n) :
    FreshPrime 0 n p ↔ p.Prime ∧ p = n+1 := by
  constructor
  · rintro ⟨hp,hd,hearlier⟩
    rw [franel_zero_order] at hd
    have hle := Nat.le_of_dvd (Nat.zero_lt_succ n) hd
    refine ⟨hp,?_⟩
    by_contra hne
    have hp2 := hp.two_le
    have h := hearlier (p-1) (by omega) (by omega)
    rw [franel_zero_order, Nat.sub_add_cancel (by omega : 1 ≤ p)] at h
    exact h (dvd_refl p)
  · rintro ⟨hp,rfl⟩
    refine ⟨hp,by rw [franel_zero_order],?_⟩
    intro k _ hk hd
    rw [franel_zero_order] at hd
    have h := Nat.le_of_dvd (Nat.zero_lt_succ k) hd
    omega

theorem primitive_zero_iff_succ_prime {n : ℕ} (hn : 0 < n) :
    primitivePrimeDivisorFranel 0 n ≠ 1 ↔ (n+1).Prime := by
  rw [primitive_ne_one_iff hn]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨hp,rfl⟩ := (fresh_prime_zero_iff hn).1 h
    exact hp
  · intro hp
    exact ⟨n+1,(fresh_prime_zero_iff hn).2 ⟨hp,rfl⟩⟩

/-- All positive-order-one terms draw from the single prime two. -/
theorem primitive_one_eq_one_of_one_lt {n : ℕ} (hn : 1 < n) :
    primitivePrimeDivisorFranel 1 n = 1 := by
  by_contra h
  obtain ⟨p,hp,hd,hearlier⟩ := (primitive_ne_one_iff (by omega : 0 < n)).1 h
  rw [franel_one_order] at hd
  have htwo := hp.dvd_of_dvd_pow hd
  exact hearlier 1 (by decide) hn (by simpa [franel_one_order] using htwo)

end OeisA242174
