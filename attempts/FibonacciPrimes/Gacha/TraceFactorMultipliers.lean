import Mathlib.Tactic

namespace MathGacha

/-- If one factor is 1 or -1 modulo G and their product is -1, the two
factors have opposite signs. The positive sign is listed first. -/
theorem oppositeFactorMultipliers {N G q t : ℕ} (hq : 1 < q) (ht : 1 < t)
    (hfac : N=q*t) (hG : G ∣ N+1) (hs : G ∣ q-1 ∨ G ∣ q+1) :
    ∃ a b : ℕ, 0<a ∧ 0<b ∧ N=(G*a+1)*(G*b-1) := by
  rcases hs with ⟨a,ha⟩|⟨b,hb⟩
  · have hqform : q=G*a+1 := by omega
    have hN : N+1=G*(a*t)+(t+1) := by rw [hfac,hqform]; ring
    have htdiv := (Nat.dvd_add_right (dvd_mul_right G (a*t))).mp (hN ▸ hG)
    obtain ⟨b,hb⟩ := htdiv
    exact ⟨a,b,by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hqform; omega,
      by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hb,
      by rw [hfac,hqform,show G*b-1=t by omega]⟩
  · have hsum : G ∣ (q+1)*t := dvd_mul_of_dvd_left (show G ∣ q+1 from ⟨b,hb⟩) _
    have hd := Nat.dvd_sub hsum hG
    have hsub : (q+1)*t-(N+1)=t-1 := by rw [hfac,add_mul,one_mul]; omega
    rw [hsub] at hd
    obtain ⟨a,ha⟩ := hd
    have htform : t=G*a+1 := by omega
    exact ⟨a,b,by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at htform; omega,
      by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hb,
      by rw [hfac,htform,show G*b-1=q by omega,Nat.mul_comm]⟩

/-- At the cubic cutoff the two signed coefficients are each strictly below
the modulus, which leaves at most two possible discriminants. -/
theorem cubicMultiplierBounds {N G a b : ℕ} (hG : 3≤G) (ha : 0<a) (hb : 0<b)
    (hN : N=(G*a+1)*(G*b-1)) (hcut : N<(G-1)^3) : a<G ∧ b<G := by
  have hGa : G ≤ G*a := by simpa using Nat.mul_le_mul_left G ha
  have hGb : G ≤ G*b := by simpa using Nat.mul_le_mul_left G hb
  have hpred : G-1+1=G := by omega
  have hprod : G*b-1+1=G*b := by omega
  have hquad : (G-1)^2+1 ≤ G*G := by nlinarith
  constructor
  · by_contra! h
    have hGa2 := Nat.mul_le_mul_left G h
    have hsq : (G-1)^2 ≤ G*a+1 := by omega
    have hlin : G-1 ≤ G*b-1 := by omega
    have := Nat.mul_le_mul hsq hlin
    rw [← hN,← pow_succ] at this
    exact (not_le_of_gt hcut) this
  · by_contra! h
    have hGb2 := Nat.mul_le_mul_left G h
    have hsq : (G-1)^2 ≤ G*b-1 := by omega
    have hlin : G-1 ≤ G*a+1 := by omega
    have := Nat.mul_le_mul hlin hsq
    rw [← hN,← pow_succ'] at this
    exact (not_le_of_gt hcut) this

end MathGacha
