import Gacha.TraceOrderCertificate
import Gacha.TraceFactorMultipliers
import Gacha.TraceCubicArithmetic

namespace MathGacha

/-- An N+1 trace-order test at the cube-root cutoff. A composite would give
two factors of opposite sign modulo G, forcing one of two discriminants to
be a square. All checks in the statement can be performed in finite rings
or by integer arithmetic. -/
theorem primeOfCubicTraceOrder {N G c : ℕ} {t : ZMod N}
    (hN : 1<N) (hG : 3≤G) (hc : N+1=G*c)
    (hsize : N<(G-1)^3) (cert : traceOrderCertificate N G t)
    (hd₀ : (Nat.sqrt ((c%G)^2+4*(c/G)))^2 ≠ (c%G)^2+4*(c/G))
    (hd₁ : (Nat.sqrt ((G-c%G)^2+4*(c/G+1)))^2 ≠ (G-c%G)^2+4*(c/G+1)) :
    N.Prime := by
  by_contra hn
  let q := N.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqN : q ∣ N := Nat.minFac_dvd _
  obtain ⟨b,hfac⟩ := hqN
  have hb : 1<b := by
    by_contra! h
    interval_cases b
    · simp at hfac
      omega
    · exact hn (by simpa [hfac] using hq)
  have hs := traceOrderDividesPrimeNeighbor (by omega : 0<G) cert hq (show q ∣ N from ⟨b,hfac⟩)
  obtain ⟨x,y,hx,hy,hxy⟩ := oppositeFactorMultipliers hq.one_lt hb hfac (show G ∣ N+1 from ⟨c,hc⟩) hs
  obtain ⟨hxG,hyG⟩ := cubicMultiplierBounds hG hx hy hxy hsize
  rcases traceCubicDiscriminant hG hx hy hxG hyG hc hxy with ⟨s,hs⟩|⟨s,hs⟩
  · rw [hs,Nat.sqrt_eq'] at hd₀
    exact hd₀ rfl
  · rw [hs,Nat.sqrt_eq'] at hd₁
    exact hd₁ rfl

end MathGacha
