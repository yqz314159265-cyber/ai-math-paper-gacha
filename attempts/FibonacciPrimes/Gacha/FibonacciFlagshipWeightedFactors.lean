import Gacha.BranchParity
import Gacha.FibonacciFlagshipCofactor
import Mathlib.Tactic

namespace MathGacha

/-- For a prime factor of `F_p`, the first coordinate records the `+1` or
`-1` residue branch modulo `p`; the second records its positive multiplier.
The list below maps the actual `primeFactorsList`, so repetitions remain. -/
def fibFactorSignedData (p q : ℕ) : ZMod (p ^ 2) × ZMod (p ^ 2) :=
  (if p ∣ q + 1 then -1 else 1,
    (((if p ∣ q + 1 then (q + 1) / p else (q - 1) / p) : ℕ) : ZMod (p ^ 2)))

def fibFactorSignedDataList (p : ℕ) : List (ZMod (p ^ 2) × ZMod (p ^ 2)) :=
  (Nat.fib p).primeFactorsList.map (fibFactorSignedData p)

/-- The signed multiplier sum, with multiplicity, over every prime factor of
`F_p`. -/
def fibFactorWeightedSum (p : ℕ) : ZMod (p ^ 2) :=
  (fibFactorSignedDataList p).map (fun z => z.1 * z.2) |>.sum

/-- Product of the branch signs, again with multiplicity. -/
def fibFactorSignProduct (p : ℕ) : ZMod (p ^ 2) :=
  (fibFactorSignedDataList p).map Prod.fst |>.prod

private theorem listMapProdEq {α β : Type*} [CommMonoid β] (l : List α)
    (f g : α → β) (h : ∀ a ∈ l, f a = g a) :
    (l.map f).prod = (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    have htail : ∀ b ∈ l, f b = g b := by
      intro b hb
      exact h b (by simp [hb])
    rw [h a (by simp), ih htail]

private theorem castListProd {n : ℕ} (l : List ℕ) :
    (l.map (fun q : ℕ => (q : ZMod n))).prod = (l.prod : ZMod n) := by
  exact (Nat.cast_list_prod (R := ZMod n) l).symm

private theorem prodIfNegEqPowCount {α : Type*} {R : Type*} [CommRing R]
    (l : List α) (P : α → Prop) [DecidablePred P] :
    (l.map (fun x => if P x then (-1 : R) else 1)).prod =
      (-1 : R) ^ l.countP P := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : P a
    · simp [h, ih]
      rw [pow_succ]
      ring
    · simp [h, ih]

/-- A genuine prime factor of `F_p` equals its signed multiplier factor modulo
`p^2`. The proof uses the established two progressions `p | q±1`. -/
theorem fibFactorSignedFactor_identity {p q : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hq : q.Prime) (hdiv : q ∣ Nat.fib p) :
    (q : ZMod (p ^ 2)) =
      signedMultiplierFactor (p : ZMod (p ^ 2)) (fibFactorSignedData p q) := by
  by_cases hneg : p ∣ q + 1
  · let k := (q + 1) / p
    have hmul : p * k = q + 1 := by
      dsimp [k]
      exact Nat.mul_div_cancel' hneg
    have hshape : q + 1 = k * p := by
      rw [Nat.mul_comm]
      exact hmul.symm
    simp only [signedMultiplierFactor, fibFactorSignedData, if_pos hneg]
    have hkcast : (((q + 1) / p : ℕ) : ZMod (p ^ 2)) =
        (k : ZMod (p ^ 2)) := rfl
    rw [hkcast]
    have hc : (q : ZMod (p ^ 2)) + 1 =
        (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hshape
    linear_combination hc
  · have hminus : p ∣ q - 1 := by
      rcases fibPrimeFactorCongruence hp hp5 hq hdiv with hm | hp1
      · exact hm
      · exact False.elim (hneg hp1)
    let k := (q - 1) / p
    have hmul : p * k = q - 1 := by
      dsimp [k]
      exact Nat.mul_div_cancel' hminus
    have hmul' : k * p = q - 1 := by simpa [Nat.mul_comm] using hmul
    have hshape : q = k * p + 1 := by
      calc
        q = (q - 1) + 1 := (Nat.sub_add_cancel hq.one_le).symm
        _ = k * p + 1 := by rw [hmul']
    simp only [signedMultiplierFactor, fibFactorSignedData, if_neg hneg]
    have hkcast : (((q - 1) / p : ℕ) : ZMod (p ^ 2)) =
        (k : ZMod (p ^ 2)) := rfl
    rw [hkcast]
    have hc : (q : ZMod (p ^ 2)) =
        (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + 1 := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hshape
    linear_combination hc

/-- Exact factor-list statement: the actual Fibonacci number, viewed modulo
`p^2`, factors into the signed multiplier factors attached to its complete
prime factor list, including multiplicity. -/
theorem fibPrimeFactorsList_signedProduct {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    (Nat.fib p : ZMod (p ^ 2)) =
      ((fibFactorSignedDataList p).map
        (fun z => signedMultiplierFactor (p : ZMod (p ^ 2)) z)).prod := by
  have hFne : Nat.fib p ≠ 0 := (Nat.fib_pos.mpr (by omega)).ne'
  have hlist : ∀ q ∈ (Nat.fib p).primeFactorsList,
      (q : ZMod (p ^ 2)) =
        signedMultiplierFactor (p : ZMod (p ^ 2)) (fibFactorSignedData p q) := by
    intro q hqmem
    exact fibFactorSignedFactor_identity hp hp5
      (Nat.prime_of_mem_primeFactorsList hqmem)
      (Nat.dvd_of_mem_primeFactorsList hqmem)
  have hprod := listMapProdEq (Nat.fib p).primeFactorsList
    (fun q : ℕ => (q : ZMod (p ^ 2)))
    (fun q => signedMultiplierFactor (p : ZMod (p ^ 2)) (fibFactorSignedData p q))
    hlist
  calc
    (Nat.fib p : ZMod (p ^ 2)) =
        ((Nat.fib p).primeFactorsList.prod : ZMod (p ^ 2)) :=
          congrArg (fun n : ℕ => (n : ZMod (p ^ 2)))
            (Nat.prod_primeFactorsList hFne).symm
    _ = ((Nat.fib p).primeFactorsList.map
        (fun q : ℕ => (q : ZMod (p ^ 2)))).prod := (castListProd _).symm
    _ = ((Nat.fib p).primeFactorsList.map
        (fun q => signedMultiplierFactor (p : ZMod (p ^ 2))
          (fibFactorSignedData p q))).prod := hprod
    _ = ((fibFactorSignedDataList p).map
        (fun z => signedMultiplierFactor (p : ZMod (p ^ 2)) z)).prod := by
          rw [fibFactorSignedDataList, List.map_map]
          rfl

/-- The desired full weighted identity: the sign product and the weighted
multiplier sum are computed from `F_p.primeFactorsList`, not an arbitrary
factor list. -/
theorem fibPrimeFactorsList_weightedIdentity {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    (Nat.fib p : ZMod (p ^ 2)) =
      fibFactorSignProduct p *
        (1 + (p : ZMod (p ^ 2)) * fibFactorWeightedSum p) := by
  rw [fibPrimeFactorsList_signedProduct hp hp5]
  have hp2zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  simpa [fibFactorSignProduct, fibFactorWeightedSum] using
    signedMultiplierProduct_modSq (p : ZMod (p ^ 2)) hp2zero
      (fibFactorSignedDataList p)

/-- The product sign agrees with the multiplicity-counted negative branch
already defined in `Gacha.BranchParity`. -/
theorem fibFactorSignProduct_eq_negativeCount {p : ℕ} :
    fibFactorSignProduct p =
      (-1 : ZMod (p ^ 2)) ^ negativeFibFactorCount p := by
  unfold fibFactorSignProduct fibFactorSignedDataList
  rw [List.map_map]
  change ((Nat.fib p).primeFactorsList.map
    (fun q => (fibFactorSignedData p q).1)).prod = _
  simp only [fibFactorSignedData]
  simpa [negativeFibFactorCount] using
    prodIfNegEqPowCount (R := ZMod (p ^ 2))
      (Nat.fib p).primeFactorsList (fun q => p ∣ q + 1)

/-- Consequently the branch-parity result controls the sign in the full
modulo-`p^2` weighted factorization, while the weighted sum retains the finer
first-order information. -/
theorem fibPrimeFactorsList_weightedIdentity_withParity {p : ℕ}
    (hp : p.Prime) (hp5 : 5 < p) :
    (Nat.fib p : ZMod (p ^ 2)) =
      ((-1 : ZMod (p ^ 2)) ^ negativeFibFactorCount p) *
        (1 + (p : ZMod (p ^ 2)) * fibFactorWeightedSum p) := by
  rw [fibPrimeFactorsList_weightedIdentity hp hp5,
    fibFactorSignProduct_eq_negativeCount]

/-- Finite calibration against the exact prime factorization `F_19=37*113`:
both factors are in the negative branch, with multipliers 2 and 6. -/
theorem fib19_weightedFactor_values :
    fibFactorSignProduct 19 = 1 ∧ fibFactorWeightedSum 19 = -8 := by
  decide +kernel

/-- The prime Fibonacci value `F_13=233` has a single factor-list entry;
its negative-branch multiplier is 18. -/
theorem fib13_weightedFactor_values :
    fibFactorSignProduct 13 = -1 ∧ fibFactorWeightedSum 13 = -18 := by
  decide +kernel

end MathGacha
