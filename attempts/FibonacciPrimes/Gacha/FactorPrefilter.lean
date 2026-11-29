import Gacha.DicksonSieve
import Gacha.IndexResidue
import Gacha.Squares
import Gacha.DicksonFactors
import Mathlib.Tactic

namespace MathGacha

/-- A prime divisor at a prime Fibonacci index must use the neighbor branch
selected by `(5/q)`, and must be 1 modulo 4. -/
theorem primeFibDivisorCandidatePrefilter
    {p q k : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hq5 : 5 < q)
    (hshape : q=k*p+1 ∨ q+1=k*p)
    (hdiv : q ∣ Nat.fib p) :
    q % 4 = 1 ∧
      ((q=k*p+1 ∧ (q%5=1 ∨ q%5=4)) ∨
       (q+1=k*p ∧ (q%5=2 ∨ q%5=3))) := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  have hpf : p=2*t+1 := by omega
  have hfour := primeFactorAtOddIndex t q hq (by simpa [hpf] using hdiv)
  have hq4 : q%4=1 := by rcases hfour with h|h <;> omega
  have hindex : p ∣ neighborIndex q :=
    (primeDivisorIffDickson hp hq hq5).mp hdiv |>.1
  have hqmod0 : q%5 ≠ 0 := by
    intro h
    have h5q : 5 ∣ q := Nat.dvd_of_mod_eq_zero h
    have heq := (Nat.dvd_prime hq).mp h5q
    omega
  have hclassResult :
      (q=k*p+1 → q%5=1 ∨ q%5=4) ∧
      (q+1=k*p → q%5=2 ∨ q%5=3) := by
    constructor
    · intro hkp
      by_cases hc : q%5=2 ∨ q%5=3
      · have hn : neighborIndex q=q+1 := by simp [neighborIndex,hc]
        have hpplus : p ∣ q+1 := by simpa [hn] using hindex
        have hpminus : p ∣ q-1 := by
          rw [show q-1=k*p by omega]
          exact dvd_mul_left p k
        have hd : p ∣ 2 := by
          have hpplusZ : (p:ℤ) ∣ (q:ℤ)+1 := by exact_mod_cast hpplus
          have hqsub : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by
            simpa using (Nat.cast_sub (show 1≤q by omega) : (↑(q-1):ℤ)=↑q-↑1)
          have hpminusZ : (p:ℤ) ∣ (q:ℤ)-1 := by
            rw [← hqsub]
            exact_mod_cast hpminus
          have hz := Int.dvd_sub hpplusZ hpminusZ
          have hz' : (p:ℤ) ∣ 2 := by
            rw [show ((q:ℤ)+1)-((q:ℤ)-1)=2 by ring] at hz
            exact hz
          exact_mod_cast hz'
        have hp2 : p≤2 := Nat.le_of_dvd (by decide : 0<2) hd
        omega
      · have hlt : q%5 < 5 := Nat.mod_lt _ (by norm_num)
        interval_cases hrem : q%5
        all_goals omega
    · intro hkp
      by_contra hc
      have hn : neighborIndex q=q-1 := by simp [neighborIndex,hc]
      have hpminus : p ∣ q-1 := by simpa [hn] using hindex
      have hpplus : p ∣ q+1 := by rw [hkp]; exact dvd_mul_left p k
      have hd : p ∣ 2 := by
        have hpplusZ : (p:ℤ) ∣ (q:ℤ)+1 := by exact_mod_cast hpplus
        have hqsub : ((q-1:ℕ):ℤ) = (q:ℤ)-1 := by
          simpa using (Nat.cast_sub (show 1≤q by omega) : (↑(q-1):ℤ)=↑q-↑1)
        have hpminusZ : (p:ℤ) ∣ (q:ℤ)-1 := by
          rw [← hqsub]
          exact_mod_cast hpminus
        have hz := Int.dvd_sub hpplusZ hpminusZ
        have hz' : (p:ℤ) ∣ 2 := by
          rw [show ((q:ℤ)+1)-((q:ℤ)-1)=2 by ring] at hz
          exact hz
        exact_mod_cast hz'
      have hp2 : p≤2 := Nat.le_of_dvd (by decide : 0<2) hd
      omega
  refine ⟨hq4, ?_⟩
  rcases hshape with hplus | hminus
  · exact Or.inl ⟨hplus, hclassResult.1 hplus⟩
  · exact Or.inr ⟨hminus, hclassResult.2 hminus⟩

/-- For odd p, the two admissible neighbor multipliers have fixed residue
classes modulo four. -/
theorem candidateMultiplierModFour
    {p q k : ℕ} (hp : p.Prime) (hp5 : 5 < p) (hq4 : q%4=1) :
    (q=k*p+1 → k%4=0) ∧ (q+1=k*p → k%4=2) := by
  have hpmod : p%4=1 ∨ p%4=3 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  constructor
  · intro hkp
    have hEq : q-1=k*p := by omega
    have hz : (k*p)%4=0 := by rw [← hEq]; omega
    have hkbound : k%4 < 4 := Nat.mod_lt _ (by decide)
    rcases hpmod with hp1 | hp3
    · interval_cases hk : k%4
      all_goals simp_all [Nat.mul_mod]
    · interval_cases hk : k%4
      all_goals simp_all [Nat.mul_mod]
  · intro hkp
    have hz : (k*p)%4=2 := by rw [← hkp]; omega
    have hkbound : k%4 < 4 := Nat.mod_lt _ (by decide)
    rcases hpmod with hp1 | hp3
    · interval_cases hk : k%4
      all_goals simp_all [Nat.mul_mod]
    · interval_cases hk : k%4
      all_goals simp_all [Nat.mul_mod]

/-- Every prime factor at a prime index beyond five has the complete local
candidate classification, including the multiplier modulo four. -/
theorem primeFibDivisorCandidatePrefilterOfDivisor
    {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hdiv : q ∣ Nat.fib p) :
    q % 4 = 1 ∧
      ((∃ k, q = k*p+1 ∧ (q%5=1 ∨ q%5=4) ∧ k%4=0) ∨
       (∃ k, q+1 = k*p ∧ (q%5=2 ∨ q%5=3) ∧ k%4=2)) := by
  have hbound := fibLeastFactorLinearBound hp hp5 hq hdiv
  have hq5 : 5 < q := by omega
  have hshape : (∃ k, q=k*p+1) ∨ (∃ k, q+1=k*p) := by
    rcases fibPrimeFactorCongruence hp hp5 hq hdiv with hm | hp
    · obtain ⟨k, hk⟩ := hm
      left
      exact ⟨k, by calc
        q = p*k+1 := by omega
        _ = k*p+1 := by rw [Nat.mul_comm]⟩
    · obtain ⟨k, hk⟩ := hp
      right
      exact ⟨k, by calc
        q+1 = p*k := hk
        _ = k*p := by rw [Nat.mul_comm]⟩
  rcases hshape with ⟨k, hkp⟩ | ⟨k, hkm⟩
  · have hc := primeFibDivisorCandidatePrefilter hp hp5 hq hq5 (Or.inl hkp) hdiv
    have hm := candidateMultiplierModFour (q:=q) (k:=k) hp hp5 hc.1
    refine ⟨hc.1, Or.inl ⟨k, hkp, ?_, ?_⟩⟩
    · exact hc.2.elim (fun h => h.2) (by intro h; omega)
    · exact hm.1 hkp
  · have hc := primeFibDivisorCandidatePrefilter hp hp5 hq hq5 (Or.inr hkm) hdiv
    have hm := candidateMultiplierModFour (q:=q) (k:=k) hp hp5 hc.1
    refine ⟨hc.1, Or.inr ⟨k, hkm, ?_, ?_⟩⟩
    · exact hc.2.elim (by intro h; omega) (fun h => h.2)
    · exact hm.2 hkm

/-- The canonical root ratio has order exactly p at a prime Fibonacci divisor. -/
theorem fibRatioFullOrderAtPrimeIndex
    {q p : ℕ} [Fact q.Prime] (hp : p.Prime) (hq5 : 5 < q) :
    ∃ r : AlgebraicClosure (ZMod q),
      r ≠ 0 ∧ r ≠ r⁻¹ ∧ r + r⁻¹ = -3 ∧
      (∀ n : ℕ, q ∣ Nat.fib n ↔ r^n = 1) ∧
      (q ∣ Nat.fib p ↔ orderOf r = p) := by
  have hq2 : q ≠ 2 := by omega
  obtain ⟨r, hr0, hrinv, htrace, hdetect⟩ := fibRatioData hq2 (by omega)
  have hrne : r ≠ 1 := by
    intro he
    rw [he, inv_one] at htrace
    have h5 : (5 : AlgebraicClosure (ZMod q)) = 0 := by linear_combination htrace
    have hdiv : q ∣ 5 :=
      (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 5).mp h5
    have hqle : q ≤ 5 := Nat.le_of_dvd (by decide : 0<5) hdiv
    omega
  have hiff : q ∣ Nat.fib p ↔ orderOf r = p := by
    constructor
    · intro hdiv
      have hrp : r^p = 1 := (hdetect p).mp hdiv
      have hord : orderOf r ∣ p := (orderOf_dvd_iff_pow_eq_one).2 hrp
      rcases (Nat.dvd_prime hp).mp hord with hone | heq
      · exact (hrne ((orderOf_eq_one_iff.mp hone))).elim
      · exact heq
    · intro heq
      apply (hdetect p).mpr
      rw [← heq]
      exact pow_orderOf_eq_one r
  exact ⟨r, hr0, hrinv, htrace, hdetect, hiff⟩

end MathGacha
