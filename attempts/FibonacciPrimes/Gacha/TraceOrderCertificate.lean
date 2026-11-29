import Gacha.BinaryPowerTrace
import Gacha.TraceOrderBound

namespace MathGacha

/-- A reciprocal-trace order certificate. The smaller exponent tests must
remain nonzero after reduction at every prime divisor of the modulus. -/
def traceOrderCertificate (N G : ℕ) (t : ZMod N) : Prop :=
  binaryPowerTrace t G = 2 ∧
  ∀ r : ℕ, r.Prime → r ∣ G → IsUnit (binaryPowerTrace t (G/r) - 2)

/-- Every prime divisor of a certified modulus lies on one of the two
signed branches modulo the certified order. -/
theorem traceOrderDividesPrimeNeighbor {N G q : ℕ} {t : ZMod N} (hG : 0<G)
    (cert : traceOrderCertificate N G t) (hq : q.Prime) (hdiv : q ∣ N) : G ∣ q-1 ∨ G ∣ q+1 := by
  let : Fact q.Prime := ⟨hq⟩
  let E := AlgebraicClosure (ZMod q)
  let red := ZMod.castHom hdiv (ZMod q)
  let f : ZMod N →+* E := (algebraMap (ZMod q) E).comp red
  obtain ⟨u,hu0,hu,hord⟩ := traceOrderBranches (red t)
  have htr : u+u⁻¹ = f t := hu
  have heval (a : ℕ) : f (binaryPowerTrace t a) = u^a + (u^a)⁻¹ := by
    rw [mapBinaryPowerTrace,← htr,binaryPowerTraceOfPair (mul_inv_cancel₀ hu0),inv_pow]
  have htwo (a : ℕ) : f (binaryPowerTrace t a)=2 ↔ u^a=1 := by
    rw [heval]
    have h := inverseTrace_eq_iff_eq_or_inv (pow_ne_zero a hu0) (one_ne_zero : (1:E)≠0)
    simpa [one_add_one_eq_two] using h
  have hmain : u^G=1 := (htwo G).mp (by rw [cert.1,map_ofNat])
  have hexact : orderOf u=G := by
    apply orderOf_eq_of_pow_and_pow_div_prime hG hmain
    intro r hr hrd hrpow
    have hunit := (cert.2 r hr hrd).map f
    rw [map_sub,map_ofNat,(htwo _).mpr hrpow,sub_self] at hunit
    exact not_isUnit_zero hunit
  simpa [hexact] using hord

theorem traceOrderLePrimeFactorSucc {N G q : ℕ} {t : ZMod N} (hG : 0<G)
    (cert : traceOrderCertificate N G t) (hq : q.Prime) (hdiv : q ∣ N) : G ≤ q+1 := by
  rcases traceOrderDividesPrimeNeighbor hG cert hq hdiv with h|h
  · exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) h

/-- A trace-order test deals with both split and nonsplit reductions at once.
For N+1 certificates a witness trace can be found using a Lucas sequence. -/
theorem primeOfTraceOrder {N G : ℕ} {t : ZMod N} (hN : 1<N) (hG : 0<G)
    (hsize : N<(G-1)^2) (cert : traceOrderCertificate N G t) : N.Prime := by
  by_contra hc
  have hq := Nat.minFac_prime (by omega : N≠1)
  have h := traceOrderLePrimeFactorSucc hG cert hq (Nat.minFac_dvd N)
  have hsmall := Nat.minFac_sq_le_self (by omega : 0<N) hc
  have hbound : G-1 ≤ N.minFac := by omega
  have hsq := Nat.pow_le_pow_left hbound 2
  omega

end MathGacha
