import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

open Finset BigOperators

set_option linter.style.haveILetI false

namespace MathGacha

abbrev ActivePrimeIndex (s : Finset ℕ) := {q // q ∈ s}

def activePrimeModulus (s : Finset ℕ) : ℕ :=
  ∏ q : ActivePrimeIndex s, q.1

noncomputable def activePrimeWeight (s : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ q ∈ s, if q ∣ k then (q : ℝ)⁻¹ else 1

noncomputable def activeCRTWeight (s : Finset ℕ)
    (x : ∀ q : ActivePrimeIndex s, ZMod q.1) : ℝ :=
  ∏ q : ActivePrimeIndex s, if x q = 0 then (q.1 : ℝ)⁻¹ else 1

theorem activePrimeWeight_crt_average (s : Finset ℕ)
    (hp : ∀ q ∈ s, q.Prime)
    [NeZero (activePrimeModulus s)]
    [∀ q : ActivePrimeIndex s, NeZero q.1] :
    (∑ x : ZMod (activePrimeModulus s), activePrimeWeight s x.val) /
        (activePrimeModulus s : ℝ) =
      ∏ q ∈ s, (1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2) := by
  classical
  let I := ActivePrimeIndex s
  let P := ∏ q : I, q.1
  have hPpos : 0 < P := by
    dsimp [P]
    exact Finset.prod_pos (fun q hq => (hp q.1 q.2).pos)
  haveI : NeZero P := ⟨hPpos.ne'⟩
  let pairwiseCoprime : Pairwise (fun q r : I => Nat.Coprime q.1 r.1) := by
    intro q r hqr
    apply (Nat.coprime_primes (hp q.1 q.2) (hp r.1 r.2)).2
    intro heq
    exact hqr (Subtype.ext heq)
  let e : ZMod P ≃+* ∀ q : I, ZMod q.1 :=
    ZMod.prodEquivPi (fun q : I => q.1) pairwiseCoprime
  have hweight (z : ZMod P) : activePrimeWeight s z.val = activeCRTWeight s (e z) := by
    unfold activePrimeWeight activeCRTWeight
    rw [← Finset.prod_coe_sort s (fun q => if q ∣ z.val then (q : ℝ)⁻¹ else 1)]
    apply Finset.prod_congr rfl
    intro q hq
    have hcoord : e z q = (z.val : ZMod q.1) := by
      rw [show z = (z.val : ZMod P) from (ZMod.natCast_zmod_val z).symm]
      rw [ZMod.prodEquivPi_apply]
      simp
    rw [hcoord]
    have hdvd : q.1 ∣ z.val ↔ (z.val : ZMod q.1) = 0 := by
      exact (ZMod.natCast_eq_zero_iff z.val q.1).symm
    simp [hdvd]
  have hsumCRT :
      (∑ z : ZMod P, activePrimeWeight s z.val) =
        ∑ x : (∀ q : I, ZMod q.1), activeCRTWeight s x := by
    exact Fintype.sum_equiv e.toEquiv _ _ hweight
  have hsumProduct :
      (∑ x : (∀ q : I, ZMod q.1), activeCRTWeight s x) =
        ∏ q : I, ∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1 := by
    exact (Fintype.prod_sum (fun q : I => fun y : ZMod q.1 =>
      if y = 0 then (q.1 : ℝ)⁻¹ else 1)).symm
  have hlocal (q : I) :
      (∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1) /
          (q.1 : ℝ) = 1 - 1 / (q.1 : ℝ) + 1 / (q.1 : ℝ)^2 := by
    have hq := hp q.1 q.2
    have hcard : Fintype.card (ZMod q.1) = q.1 := ZMod.card q.1
    have hsum :
        (∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1) =
          (q.1 : ℝ) - 1 + (q.1 : ℝ)⁻¹ := by
      have hsplit :
          (∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1) =
            (∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 0) +
              ∑ y : ZMod q.1, if y = 0 then 0 else 1 := by
        calc
          _ = ∑ y : ZMod q.1,
              ((if y = 0 then (q.1 : ℝ)⁻¹ else 0) + (if y = 0 then 0 else 1)) := by
                apply Finset.sum_congr rfl
                intro y hy
                by_cases h : y = 0 <;> simp [h]
          _ = _ := Finset.sum_add_distrib
      rw [hsplit]
      have hcount : (∑ y : ZMod q.1, if y = 0 then (0 : ℝ) else 1) =
          (q.1 : ℝ) - 1 := by
        rw [show (∑ y ∈ (Finset.univ : Finset (ZMod q.1)),
            if y = 0 then (0 : ℝ) else 1) =
            ∑ y ∈ (Finset.univ : Finset (ZMod q.1)), if y ≠ 0 then (1 : ℝ) else 0 by
              apply Finset.sum_congr rfl
              intro y hy
              by_cases h : y = 0 <;> simp [h]]
        rw [Finset.sum_boole]
        have herase :
            (Finset.univ : Finset (ZMod q.1)).filter (fun y => y ≠ 0) =
              Finset.univ.erase 0 := by
          ext y
          simp
        rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
        rw [Nat.cast_sub hq.one_le]
        norm_num
      rw [hcount]
      simp [add_comm]
    rw [hsum]
    have hqpos : (0 : ℝ) < q.1 := by exact_mod_cast hq.pos
    field_simp
  have hprodLocal :
      (∏ q : I, ∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1) /
          (P : ℝ) =
        ∏ q : I, (1 - 1 / (q.1 : ℝ) + 1 / (q.1 : ℝ)^2) := by
    have hPcast : (P : ℝ) = ∏ q : I, (q.1 : ℝ) := by
      simp [P, Nat.cast_prod]
    rw [hPcast]
    change
      (∏ q ∈ (Finset.univ : Finset I),
        (∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1)) /
        (∏ q ∈ (Finset.univ : Finset I), (q.1 : ℝ)) = _
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    exact hlocal q
  calc
    _ = ((∑ z : ZMod P, activePrimeWeight s z.val) : ℝ) /
          (P : ℝ) := by rfl
    _ = ((∑ x : (∀ q : I, ZMod q.1), activeCRTWeight s x) : ℝ) /
          (P : ℝ) := by rw [hsumCRT]
    _ = (∏ q : I, ∑ y : ZMod q.1, if y = 0 then (q.1 : ℝ)⁻¹ else 1) /
          (P : ℝ) := by rw [hsumProduct]
    _ = ∏ q : I, (1 - 1 / (q.1 : ℝ) + 1 / (q.1 : ℝ)^2) := hprodLocal
    _ = ∏ q ∈ s, (1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2) := by
      exact Finset.prod_coe_sort s
        (fun q => 1 - 1 / (q : ℝ) + 1 / (q : ℝ)^2)

end MathGacha
