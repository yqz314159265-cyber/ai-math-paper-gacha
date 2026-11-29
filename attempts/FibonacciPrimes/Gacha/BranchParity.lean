import Gacha.IndexResidue
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic

namespace MathGacha

/-- Number of prime factors of `F_p`, counted with multiplicity, that are
congruent to `-1` modulo `p`. -/
def negativeFibFactorCount (p : ℕ) : ℕ :=
  (Nat.fib p).primeFactorsList.countP (fun q => p ∣ q + 1)

theorem fibFactorCastSign {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hdiv : q ∣ Nat.fib p) :
    (q : ZMod p) = if p ∣ q + 1 then -1 else 1 := by
  rcases fibPrimeFactorCongruence hp hp5 hq hdiv with hminus | hplus
  · have hnot : ¬ p ∣ q + 1 := by
      intro hd
      have hminusZ : (p : ℤ) ∣ (q : ℤ) - 1 := by
        have hsub : ((q-1 : ℕ) : ℤ) = (q : ℤ) - 1 := by
          simpa using (Nat.cast_sub (Nat.le_trans (by decide : 1 ≤ 2) hq.two_le) :
            (↑(q-1) : ℤ) = ↑q - 1)
        rw [← hsub]
        exact_mod_cast hminus
      have hplusZ : (p : ℤ) ∣ (q : ℤ) + 1 := by exact_mod_cast hd
      have htwoZ : (p : ℤ) ∣ 2 := by
        have h := Int.dvd_sub hplusZ hminusZ
        norm_num at h ⊢
        exact h
      have htwo : p ∣ 2 := by exact_mod_cast htwoZ
      have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) htwo
      omega
    have hmod : q ≡ 1 [MOD p] :=
      ((Nat.modEq_iff_dvd' (Nat.le_trans (by decide : 1 ≤ 2) hq.two_le)).2 hminus).symm
    have hcast : (q : ZMod p) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff q 1 p).2 hmod
    rw [if_neg hnot]
    exact hcast
  · have hz : (q : ZMod p) + 1 = 0 := by
      have hcast0 : ((q + 1 : ℕ) : ZMod p) = 0 :=
        (CharP.cast_eq_zero_iff (ZMod p) p (q + 1)).2 hplus
      simpa using hcast0
    have hcast : (q : ZMod p) = -1 := by linear_combination hz
    rw [if_pos hplus]
    exact hcast

theorem factorListProductSigns {p : ℕ} (l : List ℕ)
    (hsign : ∀ q ∈ l, (q : ZMod p) = if p ∣ q + 1 then -1 else 1) :
    ((l.prod : ℕ) : ZMod p) = (-1 : ZMod p) ^ l.countP (fun q => p ∣ q + 1) := by
  induction l with
  | nil => simp
  | cons q l ih =>
    have hq := hsign q (by simp)
    have htail : ∀ r ∈ l, (r : ZMod p) = if p ∣ r + 1 then -1 else 1 := by
      intro r hr
      exact hsign r (by simp [hr])
    rw [List.prod_cons, Nat.cast_mul, List.countP_cons, hq, ih htail]
    by_cases hn : p ∣ q + 1 <;> simp [hn, pow_succ, mul_comm]

theorem fibResidueNegativeIff {p : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p) :
    (Nat.fib p : ZMod p) = -1 ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  have hsign : (Nat.fib p : ZMod p) = (legendreSym p 5 : ZMod p) :=
    fib_prime_index_eq_legendre hp (by omega) (by omega)
  have hchar : legendreSym p 5 = -1 ↔ p % 5 = 2 ∨ p % 5 = 3 :=
    legendreSym_five_eq_neg_one_iff (by omega)
  have hnotEq : (1 : ZMod p) ≠ -1 := by
    intro he
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by linear_combination he)
    have hp2 : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  rw [hsign]
  constructor
  · intro h
    rcases (legendreSym.eq_one_or_neg_one p (a := 5) (by
        have h5 : (5 : ZMod p) ≠ 0 := by
          intro hz
          have hd : p ∣ 5 := (CharP.cast_eq_zero_iff (ZMod p) p 5).mp hz
          have hp5eq : p = 5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hd |>.resolve_left (by omega)
          omega
        exact_mod_cast h5)) with hpos | hneg
    · have hposCast : (legendreSym p 5 : ZMod p) = 1 := by simp [hpos]
      exact False.elim (hnotEq (hposCast.symm.trans h))
    · exact hchar.mp hneg
  · intro h
    have hneg := hchar.mpr h
    simp [hneg]

theorem zmodOneNeNegOne {p : ℕ} (hp2 : 2 < p) :
    (1 : ZMod p) ≠ -1 := by
  intro he
  have hd : p ∣ 2 := (CharP.cast_eq_zero_iff (ZMod p) p 2).mp (by linear_combination he)
  have hp2' : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
  omega

/-- At a prime index `p > 5`, the parity of negative-residue prime factors of
`F_p`, counted with multiplicity, is exactly the quadratic-character sign of 5. -/
theorem negativeFibFactorCountParity {p : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p) :
    (negativeFibFactorCount p % 2 = 1) ↔ p % 5 = 2 ∨ p % 5 = 3 := by
  let n := negativeFibFactorCount p
  have hFpos : Nat.fib p ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  have hlist : ∀ q ∈ (Nat.fib p).primeFactorsList,
      (q : ZMod p) = if p ∣ q + 1 then -1 else 1 := by
    intro q hq
    exact fibFactorCastSign hp hp5 (Nat.prime_of_mem_primeFactorsList hq)
      (Nat.dvd_of_mem_primeFactorsList hq)
  have hprod := factorListProductSigns (Nat.fib p).primeFactorsList hlist
  rw [Nat.prod_primeFactorsList hFpos] at hprod
  have hminus := fibResidueNegativeIff hp hp5
  have hnotEq := zmodOneNeNegOne (p:=p) (by omega)
  have hpowParity : ((-1 : ZMod p) ^ n = -1) ↔ n % 2 = 1 := by
    constructor
    · intro hpow
      have hcases : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hcases with he | ho
      · have hn : n = 2 * (n / 2) := by omega
        rw [hn, pow_mul] at hpow
        simp at hpow
        exact (hnotEq hpow).elim
      · exact ho
    · intro ho
      have hn : n = 2 * (n / 2) + 1 := by omega
      rw [hn, pow_add, pow_mul]
      simp
  have hprodNeg : ((-1 : ZMod p) ^ n = -1) ↔ ((Nat.fib p : ZMod p) = -1) := by
    change ((-1 : ZMod p) ^ (Nat.fib p).primeFactorsList.countP
      (fun q => p ∣ q + 1) = -1) ↔ _
    rw [← hprod]
  have hpar : ((-1 : ZMod p) ^ n = -1) ↔ negativeFibFactorCount p % 2 = 1 := by
    simpa [n] using hpowParity
  exact hpar.symm.trans (hprodNeg.trans hminus)

/-- For a semiprime factorization `F_p=q*r`, the two prime factors use the same
neighbor branch exactly when `p` is `±1 mod 5`; they use opposite branches for
`p` congruent to `±2 mod 5`. -/
theorem semiprimeFibFactorBranchPairing {p q r : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p) (hq : q.Prime) (hr : r.Prime)
    (hfactor : Nat.fib p = q*r) :
    ((p % 5 = 1 ∨ p % 5 = 4) ↔ ((p ∣ q + 1) ↔ (p ∣ r + 1))) ∧
    ((p % 5 = 2 ∨ p % 5 = 3) ↔ ((p ∣ q + 1) ≠ (p ∣ r + 1))) := by
  have hqdiv : q ∣ Nat.fib p := by rw [hfactor]; exact dvd_mul_right q r
  have hrdiv : r ∣ Nat.fib p := by rw [hfactor]; exact dvd_mul_left r q
  have hqsign := fibFactorCastSign hp hp5 hq hqdiv
  have hrsign := fibFactorCastSign hp hp5 hr hrdiv
  have hprod : (Nat.fib p : ZMod p) = (q : ZMod p) * (r : ZMod p) := by
    rw [hfactor]
    simp
  have hnegative := fibResidueNegativeIff hp hp5
  have hnotEq := zmodOneNeNegOne (p:=p) (by omega)
  have hmod5ne : p % 5 ≠ 0 := by
    intro hz
    have hd : 5 ∣ p := Nat.dvd_of_mod_eq_zero hz
    rcases (Nat.dvd_prime hp).mp hd with hone | heq
    · omega
    · subst p
      norm_num at hz
      omega
  have hmod5lt : p % 5 < 5 := Nat.mod_lt _ (by decide)
  have hresidues : p % 5 = 1 ∨ p % 5 = 2 ∨ p % 5 = 3 ∨ p % 5 = 4 := by
    interval_cases hrem : p % 5 <;> omega
  have hclasses :
      (p % 5 = 1 ∨ p % 5 = 4) ↔ ¬ (p % 5 = 2 ∨ p % 5 = 3) := by
    rcases hresidues with h1 | h2 | h3 | h4 <;> simp_all
  have hpositive : ((Nat.fib p : ZMod p) = 1) ↔ p % 5 = 1 ∨ p % 5 = 4 := by
    constructor
    · intro hpos
      by_contra hclass
      rcases hresidues with h1 | h2 | h3 | h4 <;> simp_all
    · intro hclass
      rcases fib_prime_index_eq_one_or_neg_one hp (by omega) (by omega) with hone | hneg
      · exact hone
      · have hnegClass := hnegative.mp hneg
        rcases hresidues with h1 | h2 | h3 | h4 <;> simp_all
  have hsameIffPositive :
      ((p ∣ q + 1) ↔ (p ∣ r + 1)) ↔ (Nat.fib p : ZMod p) = 1 := by
    constructor
    · intro hsame
      by_cases hqneg : p ∣ q + 1
      · have hrneg := hsame.mp hqneg
        rw [hprod, hqsign, hrsign, if_pos hqneg, if_pos hrneg]
        simp
      · have hrnot : ¬ p ∣ r + 1 := fun hr => hqneg (hsame.mpr hr)
        rw [hprod, hqsign, hrsign, if_neg hqneg, if_neg hrnot]
        simp
    · intro hpos
      by_cases hqneg : p ∣ q + 1
      · by_cases hrneg : p ∣ r + 1
        · simp [hqneg, hrneg]
        · exfalso
          apply hnotEq
          calc
            (1 : ZMod p) = (Nat.fib p : ZMod p) := hpos.symm
            _ = (q : ZMod p) * (r : ZMod p) := hprod
            _ = -1 := by simp [hqsign, hrsign, hqneg, hrneg]
      · by_cases hrneg : p ∣ r + 1
        · exfalso
          apply hnotEq
          calc
            (1 : ZMod p) = (Nat.fib p : ZMod p) := hpos.symm
            _ = (q : ZMod p) * (r : ZMod p) := hprod
            _ = -1 := by simp [hqsign, hrsign, hqneg, hrneg]
        · simp [hqneg, hrneg]
  have hoppositeIffNegative :
      ((p ∣ q + 1) ≠ (p ∣ r + 1)) ↔ (Nat.fib p : ZMod p) = -1 := by
    constructor
    · intro hopposite
      by_cases hqneg : p ∣ q + 1
      · by_cases hrneg : p ∣ r + 1
        · exact False.elim (hopposite (propext (by simp [hqneg, hrneg])))
        · rw [hprod, hqsign, hrsign, if_pos hqneg, if_neg hrneg]
          simp
      · by_cases hrneg : p ∣ r + 1
        · rw [hprod, hqsign, hrsign, if_neg hqneg, if_pos hrneg]
          simp
        · exact False.elim (hopposite (propext (by simp [hqneg, hrneg])))
    · intro hneg
      by_cases hqneg : p ∣ q + 1
      · by_cases hrneg : p ∣ r + 1
        · exfalso
          apply hnotEq
          calc
            (1 : ZMod p) = (Nat.fib p : ZMod p) := by
              rw [hprod, hqsign, hrsign, if_pos hqneg, if_pos hrneg]
              simp
            _ = -1 := hneg
        · simp [hqneg, hrneg]
      · by_cases hrneg : p ∣ r + 1
        · simp [hqneg, hrneg]
        · exfalso
          apply hnotEq
          calc
            (1 : ZMod p) = (Nat.fib p : ZMod p) := by
              rw [hprod, hqsign, hrsign, if_neg hqneg, if_neg hrneg]
              simp
            _ = -1 := hneg
  exact ⟨hpositive.symm.trans hsameIffPositive.symm,
    hnegative.symm.trans hoppositeIffNegative.symm⟩

end MathGacha
