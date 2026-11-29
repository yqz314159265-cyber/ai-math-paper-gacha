import OEISA086766Counterexample
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic
import Mathlib.Order.Lattice.Nat
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

/-!
An explicit family of non-powers of ten on which A086766 vanishes.
For j ≥ 1 take S = 1 + 100 + ... + 100^(j-1) and n = 10(101S+1)^2.
The original sequence is imported from its source-locked module.
-/
namespace OEISA086766Family

open OeisA86766Counterexample

def sourceCandidate (n d r : ℕ) : ℕ :=
  (n * ∑ i ∈ Finset.range r, (10 ^ d) ^ i) * 10 + 1

lemma a_zero_of_all_candidates_composite (n : ℕ) (hn : n ≠ 0)
    (hbad : ∀ r : ℕ, 0 < r →
      ¬ (sourceCandidate n (Nat.digits 10 n).length r).Prime) : a n = 0 := by
  rw [a, if_neg hn]
  change sInf {r : ℕ | 0 < r ∧
    (sourceCandidate n (Nat.digits 10 n).length r).Prime} = 0
  have hempty : {r : ℕ | 0 < r ∧
      (sourceCandidate n (Nat.digits 10 n).length r).Prime} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hr, hp⟩
      exact False.elim (hbad r hr hp)
    · simp
  rw [hempty]
  exact Nat.sInf_empty

def geomSum (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (100 : ℕ) ^ i
def T (j : ℕ) : ℕ := 10 ^ (2 * j + 1)
def A (j : ℕ) : ℕ := 1010 * geomSum j + 10
def B (j : ℕ) : ℕ := 200 * geomSum j + 1
def familyN (j : ℕ) : ℕ := 10 * (101 * geomSum j + 1) ^ 2
def familySum (j r : ℕ) : ℕ := ∑ i ∈ Finset.range r, (T j ^ 2) ^ i
def familyCandidate (j r : ℕ) : ℕ := A j ^ 2 * familySum j r + 1
def familyLeft (j r : ℕ) : ℕ := A j * T j ^ r - B j
def familyRight (j r : ℕ) : ℕ := A j * T j ^ r + B j

lemma geomSum_formula (j : ℕ) : geomSum j * 99 + 1 = 100 ^ j := by
  have h := geom_sum_mul_add (99 : ℕ) j
  simpa [geomSum] using h

lemma T_formula (j : ℕ) : T j = 990 * geomSum j + 10 := by
  have hg := geomSum_formula j
  calc
    T j = 10 ^ (2 * j) * 10 := by
      simp only [T, pow_add]
      norm_num
    _ = (10 ^ 2) ^ j * 10 := by rw [pow_mul]
    _ = 100 ^ j * 10 := by norm_num
    _ = 990 * geomSum j + 10 := by nlinarith

lemma Asq_add_one_eq_Bsq_add_Tsq (j : ℕ) :
    A j ^ 2 + 1 = B j ^ 2 + T j ^ 2 := by
  rw [T_formula]
  simp only [A, B]
  ring

lemma familyN_times_ten (j : ℕ) : 10 * familyN j = A j ^ 2 := by
  simp only [familyN, A]
  ring

lemma T_sq_ge_one (j : ℕ) : 1 ≤ T j ^ 2 := by
  unfold T
  exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))

lemma Asq_eq_Bsq_add_K (j : ℕ) :
    A j ^ 2 = B j ^ 2 + (T j ^ 2 - 1) := by
  have h := Asq_add_one_eq_Bsq_add_Tsq j
  have ht := T_sq_ge_one j
  omega

lemma family_factorization_add_Bsq (j r : ℕ) :
    (T j ^ 2 - 1) * familyCandidate j r + B j ^ 2 =
      A j ^ 2 * (T j ^ 2) ^ r := by
  have ht := T_sq_ge_one j
  have hg0 := geom_sum_mul_add (T j ^ 2 - 1) r
  have hg : familySum j r * (T j ^ 2 - 1) + 1 = (T j ^ 2) ^ r := by
    simpa [familySum, Nat.sub_add_cancel ht] using hg0
  conv_lhs => rw [familyCandidate, Asq_eq_Bsq_add_K j]
  calc
    (T j ^ 2 - 1) * ((B j ^ 2 + (T j ^ 2 - 1)) * familySum j r + 1) + B j ^ 2 =
        (B j ^ 2 + (T j ^ 2 - 1)) *
          ((T j ^ 2 - 1) * familySum j r + 1) := by ring
    _ = A j ^ 2 * ((T j ^ 2 - 1) * familySum j r + 1) := by
      rw [← Asq_eq_Bsq_add_K j]
    _ = A j ^ 2 * (familySum j r * (T j ^ 2 - 1) + 1) := by
      rw [Nat.mul_comm (T j ^ 2 - 1) (familySum j r)]
    _ = A j ^ 2 * (T j ^ 2) ^ r := by rw [hg]

lemma family_factor_product_add_Bsq (j r : ℕ)
    (hBX : B j ≤ A j * T j ^ r) :
    familyLeft j r * familyRight j r + B j ^ 2 =
      A j ^ 2 * (T j ^ r) ^ 2 := by
  let x : ℕ := A j * T j ^ r
  let c : ℕ := x - B j
  have hsub : c + B j = x := by
    dsimp [c, x]
    exact Nat.sub_add_cancel hBX
  change c * (x + B j) + B j ^ 2 = A j ^ 2 * (T j ^ r) ^ 2
  have hsq : x ^ 2 = A j ^ 2 * (T j ^ r) ^ 2 := by
    dsimp [x]
    ring
  calc
    c * (x + B j) + B j ^ 2 = c * ((c + B j) + B j) + B j ^ 2 := by rw [hsub]
    _ = (c + B j) ^ 2 := by ring
    _ = x ^ 2 := by rw [hsub]
    _ = A j ^ 2 * (T j ^ r) ^ 2 := hsq

lemma family_factorization (j r : ℕ)
    (hBX : B j ≤ A j * T j ^ r) :
    (T j ^ 2 - 1) * familyCandidate j r =
      familyLeft j r * familyRight j r := by
  have hsum := family_factorization_add_Bsq j r
  have hprod := family_factor_product_add_Bsq j r hBX
  have hpow : (T j ^ 2) ^ r = (T j ^ r) ^ 2 := by
    simp only [← pow_mul, Nat.mul_comm]
  exact Nat.add_right_cancel (hsum.trans (by rw [hpow]; exact hprod.symm))

lemma family_parameters (j : ℕ) (hj : 1 ≤ j) :
    1 ≤ T j ∧ 0 < B j ∧ B j < A j ∧ T j < A j := by
  have hs : 1 ≤ geomSum j := by
    unfold geomSum
    have hmem : 0 ∈ Finset.range j := by simp; omega
    have h := Finset.single_le_sum
      (f := fun i => (100 : ℕ) ^ i) (fun _ _ => Nat.zero_le _) hmem
    simpa using h
  constructor
  · unfold T
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by norm_num))
  constructor
  · unfold B
    omega
  constructor
  · rw [A, B]
    nlinarith [hs]
  · rw [T_formula, A]
    nlinarith [hs]

lemma right_factor_upper (j r : ℕ) (hj : 1 ≤ j) (_hr : 0 < r)
    (w : ℕ) (hw : 1 ≤ w) (hpow : T j ^ r = T j * w) :
    A j * T j ^ r + B j < A j ^ 2 * w ^ 2 + 1 := by
  obtain ⟨_hT, _hBpos, hBA, hAT⟩ := family_parameters j hj
  let x := A j * w
  have hAx : A j ≤ x := by
    dsimp [x]
    calc
      A j = A j * 1 := by simp
      _ ≤ A j * w := Nat.mul_le_mul_left (A j) hw
  have hTx : T j < x := lt_of_lt_of_le hAT hAx
  have hxdif : 1 ≤ x - T j := by omega
  have hxprod : x ≤ x * (x - T j) := by
    calc
      x = x * 1 := by simp
      _ ≤ x * (x - T j) := Nat.mul_le_mul_left x hxdif
  have hBprod : B j < x * (x - T j) := lt_of_lt_of_le (lt_of_lt_of_le hBA hAx) hxprod
  have hdecomp : x * T j + x * (x - T j) = x * x := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hR : A j * T j ^ r + B j = x * T j + B j := by
    rw [hpow]
    dsimp [x]
    ring
  have hsq : x * x = A j ^ 2 * w ^ 2 := by
    dsimp [x]
    ring
  rw [hR, ← hsq]
  omega

lemma family_sum_lower (j r : ℕ) (hr : 0 < r) :
    (T j ^ (r - 1)) ^ 2 ≤ familySum j r := by
  have hpow : (T j ^ (r - 1)) ^ 2 = (T j ^ 2) ^ (r - 1) := by
    simp only [← pow_mul, Nat.mul_comm]
  rw [hpow]
  unfold familySum
  apply Finset.single_le_sum (fun _ _ => Nat.zero_le _)
  · simp
    omega

lemma family_factors_below (j r : ℕ) (hj : 1 ≤ j) (hr : 0 < r) :
    0 < familyLeft j r ∧ familyLeft j r < familyCandidate j r ∧
      0 < familyRight j r ∧ familyRight j r < familyCandidate j r := by
  obtain ⟨hT, hBpos, hBA, hAT⟩ := family_parameters j hj
  let w := T j ^ (r - 1)
  have hw : 1 ≤ w := by
    dsimp [w]
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hpow : T j ^ r = T j * w := by
    dsimp [w]
    have he : r = (r - 1) + 1 := by omega
    calc
      T j ^ r = T j ^ ((r - 1) + 1) := congrArg (T j ^ ·) he
      _ = T j ^ (r - 1) * T j := by rw [pow_succ]
      _ = T j * T j ^ (r - 1) := by ring
  have hBX : B j ≤ A j * T j ^ r := by
    rw [hpow]
    have hAw : A j ≤ A j * w := by
      calc
        A j = A j * 1 := by simp
        _ ≤ A j * w := Nat.mul_le_mul_left (A j) (by omega)
    have hTAw : A j * w ≤ A j * w * T j := by
      calc
        A j * w = A j * w * 1 := by simp
        _ ≤ A j * w * T j := Nat.mul_le_mul_left (A j * w) hT
    calc
      B j ≤ A j * w := Nat.le_of_lt (lt_of_lt_of_le hBA hAw)
      _ ≤ A j * w * T j := hTAw
      _ = A j * (T j * w) := by ring
  have hsum := family_sum_lower j r hr
  have hlow : A j ^ 2 * w ^ 2 + 1 ≤ familyCandidate j r := by
    dsimp [familyCandidate]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (A j ^ 2) hsum) 1
  have hRlt := right_factor_upper j r hj hr w hw hpow
  have hRight : familyRight j r < familyCandidate j r := by
    dsimp [familyRight] at hRlt ⊢
    exact lt_of_lt_of_le hRlt hlow
  have hLpos : 0 < familyLeft j r := by
    dsimp [familyLeft]
    rw [hpow]
    have hAw : A j ≤ A j * w := by
      calc
        A j = A j * 1 := by simp
        _ ≤ A j * w := Nat.mul_le_mul_left (A j) hw
    have hX : B j < A j * w := lt_of_lt_of_le hBA hAw
    have hTAw : A j * w ≤ A j * w * T j := by
      calc
        A j * w = A j * w * 1 := by simp
        _ ≤ A j * w * T j := Nat.mul_le_mul_left (A j * w) hT
    have hsmall : B j < A j * T j * w := by
      calc
        B j < A j * w := hX
        _ ≤ A j * w * T j := hTAw
        _ = A j * T j * w := by ring
    have heq : A j * (T j * w) = A j * T j * w := by ring
    rw [heq]
    exact Nat.sub_pos_of_lt hsmall
  have hLlt : familyLeft j r < familyRight j r := by
    dsimp [familyLeft, familyRight]
    omega
  exact ⟨hLpos, hLlt.trans hRight, by omega, hRight⟩

lemma family_candidate_not_prime (j r : ℕ) (hj : 1 ≤ j) (hr : 0 < r) :
    ¬ (familyCandidate j r).Prime := by
  intro hp
  have hbounds := family_factors_below j r hj hr
  have hLp := hbounds.1
  have hLlt := hbounds.2.1
  have hRp := hbounds.2.2.1
  have hRlt := hbounds.2.2.2
  have hBX : B j ≤ A j * T j ^ r := by
    have h := hLp
    dsimp [familyLeft] at h
    omega
  have hfac := family_factorization j r hBX
  have hdiv : familyCandidate j r ∣ familyLeft j r * familyRight j r := by
    rw [← hfac]
    exact ⟨T j ^ 2 - 1, by ring⟩
  rcases hp.dvd_mul.mp hdiv with hL | hR
  · have := Nat.le_of_dvd (by omega : 0 < familyLeft j r) hL
    omega
  · have := Nat.le_of_dvd (by omega : 0 < familyRight j r) hR
    omega

lemma family_candidate_eq_source (j r : ℕ)
    (hd : (Nat.digits 10 (familyN j)).length = 4 * j + 2) :
    sourceCandidate (familyN j) (Nat.digits 10 (familyN j)).length r =
      familyCandidate j r := by
  simp only [sourceCandidate, hd]
  have hbase : 10 ^ (4 * j + 2) = T j ^ 2 := by
    unfold T
    rw [← pow_mul]
    congr 1
    omega
  rw [hbase]
  change (familyN j * familySum j r) * 10 + 1 = familyCandidate j r
  rw [familyCandidate]
  calc
    (familyN j * familySum j r) * 10 + 1 =
        (10 * familyN j) * familySum j r + 1 := by ring
    _ = A j ^ 2 * familySum j r + 1 := by rw [familyN_times_ten]

theorem family_a_zero_of_digits (j : ℕ) (hj : 1 ≤ j)
    (hd : (Nat.digits 10 (familyN j)).length = 4 * j + 2) :
    a (familyN j) = 0 := by
  have hn : familyN j ≠ 0 := by
    unfold familyN
    have hsquare : 0 < (101 * geomSum j + 1) ^ 2 := by positivity
    omega
  apply a_zero_of_all_candidates_composite (familyN j) hn
  intro r hr
  rw [family_candidate_eq_source j r hd]
  exact family_candidate_not_prime j r hj hr

def familyRoot (j : ℕ) : ℕ := 101 * geomSum j + 1

theorem geomSum_succ (j : ℕ) : geomSum (j + 1) = geomSum j + 100 ^ j := by
  simp [geomSum, Finset.sum_range_succ]

theorem geomSum_pos {j : ℕ} (hj : 1 ≤ j) : 0 < geomSum j := by
  cases j with
  | zero => omega
  | succ j => rw [geomSum_succ]; positivity

theorem familyRoot_lower {j : ℕ} (hj : 1 ≤ j) : 100 ^ j < familyRoot j := by
  have hg := geomSum_formula j
  have hs := geomSum_pos hj
  unfold familyRoot
  nlinarith

theorem familyRoot_upper (j : ℕ) : familyRoot j < 2 * 100 ^ j := by
  have hg := geomSum_formula j
  unfold familyRoot
  nlinarith [Nat.zero_le (geomSum j)]

theorem pow_core (j : ℕ) : 10 ^ (4 * j) = (100 ^ j) ^ 2 := by
  calc
    10 ^ (4 * j) = 10 ^ ((2 * j) * 2) := by congr 1; omega
    _ = (10 ^ (2 * j)) ^ 2 := by rw [pow_mul]
    _ = ((10 ^ 2) ^ j) ^ 2 := by rw [pow_mul]
    _ = (100 ^ j) ^ 2 := by norm_num

theorem pow_lower (j : ℕ) : 10 ^ (4 * j + 1) = 10 * (100 ^ j) ^ 2 := by
  calc
    10 ^ (4 * j + 1) = 10 ^ (4 * j) * 10 := by rw [pow_succ]
    _ = 10 * (100 ^ j) ^ 2 := by rw [pow_core]; ring

theorem pow_upper (j : ℕ) : 10 ^ (4 * j + 2) = 100 * (100 ^ j) ^ 2 := by
  calc
    10 ^ (4 * j + 2) = 10 ^ (4 * j) * 10 ^ 2 := by rw [pow_add]
    _ = 100 * (100 ^ j) ^ 2 := by rw [pow_core]; norm_num; ring

theorem n_lower_bound {j : ℕ} (hj : 1 ≤ j) : 10 ^ (4 * j + 1) < familyN j := by
  have hx := familyRoot_lower hj
  have hsq : (100 ^ j) ^ 2 < (familyRoot j) ^ 2 := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  unfold familyN
  rw [pow_lower]
  exact Nat.mul_lt_mul_of_pos_left hsq (by norm_num)

theorem n_upper_bound (j : ℕ) : familyN j < 10 ^ (4 * j + 2) := by
  have hx := familyRoot_upper j
  have hsq : (familyRoot j) ^ 2 < 4 * (100 ^ j) ^ 2 := by
    calc
      (familyRoot j) ^ 2 < (2 * 100 ^ j) ^ 2 := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
      _ = 4 * (100 ^ j) ^ 2 := by ring
  have hmul : 10 * (familyRoot j) ^ 2 < 40 * (100 ^ j) ^ 2 := by
    calc
      10 * (familyRoot j) ^ 2 < 10 * (4 * (100 ^ j) ^ 2) := Nat.mul_lt_mul_of_pos_left hsq (by norm_num)
      _ = 40 * (100 ^ j) ^ 2 := by ring
  have hcoeff : 40 * (100 ^ j) ^ 2 < 100 * (100 ^ j) ^ 2 :=
    Nat.mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  calc
    familyN j = 10 * (familyRoot j) ^ 2 := rfl
    _ < 100 * (100 ^ j) ^ 2 := hmul.trans hcoeff
    _ = 10 ^ (4 * j + 2) := (pow_upper j).symm

theorem decimal_digit_count {j : ℕ} (hj : 1 ≤ j) :
    (Nat.digits 10 (familyN j)).length = 4 * j + 2 := by
  have hlo := n_lower_bound hj
  have hhi := n_upper_bound j
  have hlenLo : 4 * j + 1 < (Nat.digits 10 (familyN j)).length :=
    (Nat.lt_digits_length_iff (by norm_num) (familyN j)).2 (by omega)
  have hlenHi : (Nat.digits 10 (familyN j)).length ≤ 4 * j + 2 :=
    (Nat.digits_length_le_iff (by norm_num) (familyN j)).2 hhi
  omega

theorem not_ten_power {j : ℕ} (hj : 1 ≤ j) (m : ℕ) : familyN j ≠ 10 ^ m := by
  intro heq
  by_cases hm : m ≤ 4 * j + 1
  · have hp : 10 ^ m ≤ 10 ^ (4 * j + 1) := Nat.pow_le_pow_right (by norm_num) hm
    have hlo := n_lower_bound hj
    omega
  · have hm' : 4 * j + 2 ≤ m := by omega
    have hp : 10 ^ (4 * j + 2) ≤ 10 ^ m := Nat.pow_le_pow_right (by norm_num) hm'
    have hhi := n_upper_bound j
    omega

theorem geomSum_strictMono : StrictMono geomSum :=
  strictMono_nat_of_lt_succ fun j => by
    rw [geomSum_succ]
    have hp : 0 < 100 ^ j := by positivity
    omega

theorem familyRoot_strictMono : StrictMono familyRoot := by
  intro i j hij
  have hs : geomSum i < geomSum j := geomSum_strictMono hij
  unfold familyRoot
  nlinarith

theorem familyN_strictMono : StrictMono familyN := by
  intro i j hij
  have hx : familyRoot i < familyRoot j := familyRoot_strictMono hij
  have hsq : (familyRoot i) ^ 2 < (familyRoot j) ^ 2 := Nat.pow_lt_pow_left hx (by decide : 2 ≠ 0)
  unfold familyN
  exact Nat.mul_lt_mul_of_pos_left hsq (by norm_num)

theorem familyN_injective : Function.Injective familyN := familyN_strictMono.injective

theorem family_a_zero {j : ℕ} (hj : 1 ≤ j) :
    OeisA86766Counterexample.a (familyN j) = 0 :=
  family_a_zero_of_digits j hj (decimal_digit_count hj)

theorem infinitely_many_counterexamples :
    {m : ℕ | 0 < m ∧ (∀ e : ℕ, m ≠ 10 ^ e) ∧ OeisA86766Counterexample.a m = 0}.Infinite := by
  have inj : Function.Injective (fun j : ℕ => familyN (j + 1)) := by
    intro i j hij
    have heq : i + 1 = j + 1 := familyN_injective hij
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro m ⟨j, rfl⟩
  have hj : 1 ≤ j + 1 := by omega
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) (n_lower_bound hj), not_ten_power hj, family_a_zero hj⟩

/-- A proper nontrivial common divisor of the repeated-block candidate and its
left difference-of-squares factor. -/
theorem familyCandidate_gcd_familyLeft_witness (j r : ℕ)
    (hj : 1 ≤ j) (hr : 0 < r) :
    1 < Nat.gcd (familyCandidate j r) (familyLeft j r) ∧
      Nat.gcd (familyCandidate j r) (familyLeft j r) < familyCandidate j r ∧
      Nat.gcd (familyCandidate j r) (familyLeft j r) ∣ familyCandidate j r := by
  have hb := family_factors_below j r hj hr
  have hLpos : 0 < familyLeft j r := hb.1
  have hLlt : familyLeft j r < familyCandidate j r := hb.2.1
  have hRpos : 0 < familyRight j r := hb.2.2.1
  have hRlt : familyRight j r < familyCandidate j r := hb.2.2.2
  have hBX : B j ≤ A j * T j ^ r := by
    have h := hLpos
    dsimp [familyLeft] at h
    omega
  have hfac := family_factorization j r hBX
  have hdiv : familyCandidate j r ∣ familyLeft j r * familyRight j r := by
    rw [← hfac]
    exact ⟨T j ^ 2 - 1, by ring⟩
  have hd_ne_one : Nat.gcd (familyCandidate j r) (familyLeft j r) ≠ 1 := by
    intro hd_one
    have hcop : Nat.Coprime (familyCandidate j r) (familyLeft j r) :=
      Nat.coprime_iff_gcd_eq_one.mpr hd_one
    have hCR : familyCandidate j r ∣ familyRight j r :=
      hcop.dvd_of_dvd_mul_left hdiv
    have hle : familyCandidate j r ≤ familyRight j r :=
      Nat.le_of_dvd hRpos hCR
    omega
  have hdpos : 0 < Nat.gcd (familyCandidate j r) (familyLeft j r) :=
    Nat.gcd_pos_of_pos_left (familyLeft j r) (by omega : 0 < familyCandidate j r)
  have h_dvd_left : Nat.gcd (familyCandidate j r) (familyLeft j r) ∣
      familyCandidate j r := Nat.gcd_dvd_left _ _
  have h_dvd_right : Nat.gcd (familyCandidate j r) (familyLeft j r) ∣
      familyLeft j r := Nat.gcd_dvd_right _ _
  have hd_lt : Nat.gcd (familyCandidate j r) (familyLeft j r) < familyCandidate j r := by
    have hle := Nat.le_of_dvd hLpos h_dvd_right
    omega
  refine ⟨by omega, hd_lt, h_dvd_left⟩

end OEISA086766Family
