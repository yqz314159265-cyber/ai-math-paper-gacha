/-
Copyright 2026 The Formal Conjectures Authors.
Licensed under the Apache License, Version 2.0.

The repeat-block closure observation for OEIS A086766.  This is credited to
sweety439's 2022 MersenneForum post; it is a formalization, not a priority claim.
-/
import OEISA086766Counterexample
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Ring.GeomSum
import Lean.Elab.Tactic.Omega

namespace OEISA086766RepeatClosure

open OeisA86766Counterexample
open Finset

def geomSum (q r : ℕ) : ℕ := ∑ i ∈ Finset.range r, q ^ i

def sourceCandidate (n d r : ℕ) : ℕ := (n * geomSum (10 ^ d) r) * 10 + 1

def repeatBlock (n d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => n + 10 ^ d * repeatBlock n d r

lemma geomSum_succ (q r : ℕ) :
    geomSum q (r + 1) = 1 + q * geomSum q r := by
  unfold geomSum
  rw [Finset.sum_range_succ']
  simp only [pow_zero, pow_succ]
  rw [← Finset.sum_mul]
  ring

lemma repeatBlock_eq_geomSum (n d r : ℕ) :
    repeatBlock n d r = n * geomSum (10 ^ d) r := by
  induction r with
  | zero => simp [repeatBlock, geomSum]
  | succ r ih =>
      rw [repeatBlock, geomSum_succ]
      rw [ih]
      ring

lemma repeatBlock_succ (n d r : ℕ) :
    repeatBlock n d (r + 1) = n + 10 ^ d * repeatBlock n d r := rfl

lemma repeatBlock_digits_length (n d : ℕ)
    (hd : (Nat.digits 10 n).length = d) :
    ∀ r : ℕ, (Nat.digits 10 (repeatBlock n d r)).length = d * r := by
  intro r
  induction r with
  | zero => simp [repeatBlock]
  | succ r ih =>
      rw [repeatBlock_succ n d r]
      rw [show 10 ^ d = 10 ^ (Nat.digits 10 n).length by rw [hd]]
      rw [← Nat.digits_append_digits (by norm_num : 0 < 10)]
      rw [List.length_append, hd, ih]
      rw [Nat.mul_add]
      omega

lemma sourceCandidate_eq_repeatBlock (n d r : ℕ) :
    sourceCandidate n d r = repeatBlock n d r * 10 + 1 := by
  rw [sourceCandidate, repeatBlock_eq_geomSum]

lemma geomSum_geom (q r : ℕ) (hq : 1 ≤ q) :
    geomSum q r * (q - 1) + 1 = q ^ r := by
  have h := geom_sum_mul_add (q - 1) r
  simpa [geomSum, Nat.sub_add_cancel hq] using h

lemma geomSum_block_product (q k r : ℕ) (hq : 1 < q) :
    geomSum q k * geomSum (q ^ k) r = geomSum q (k * r) := by
  have hq1 : 1 ≤ q := by omega
  have hqk : 1 ≤ q ^ k := by
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (by omega))
  have hk := geomSum_geom q k hq1
  have hr := geomSum_geom (q ^ k) r hqk
  have hkr := geomSum_geom q (k * r) hq1
  have hpow : (q ^ k) ^ r = q ^ (k * r) := by rw [← pow_mul]
  have hkMul : geomSum q k * (q - 1) = q ^ k - 1 := by omega
  have hrMul : geomSum (q ^ k) r * (q ^ k - 1) = q ^ (k * r) - 1 := by
    rw [hpow] at hr
    omega
  have hsum :
      (geomSum q k * geomSum (q ^ k) r) * (q - 1) + 1 =
        geomSum q (k * r) * (q - 1) + 1 := by
    calc
      _ = geomSum (q ^ k) r * (geomSum q k * (q - 1)) + 1 := by ring
      _ = geomSum (q ^ k) r * (q ^ k - 1) + 1 := by rw [hkMul]
      _ = q ^ (k * r) := by omega
      _ = geomSum q (k * r) * (q - 1) + 1 := by rw [hkr]
  exact Nat.mul_right_cancel (by omega : 0 < q - 1) (Nat.add_right_cancel hsum)

lemma repeatBlock_comp (n d k r : ℕ) :
    0 < d →
    repeatBlock (repeatBlock n d k) (d * k) r = repeatBlock n d (k * r) := by
  intro hd
  have hbase : 10 ^ (d * k) = (10 ^ d) ^ k := by rw [← pow_mul]
  calc
    repeatBlock (repeatBlock n d k) (d * k) r =
        repeatBlock n d k * geomSum (10 ^ (d * k)) r :=
          repeatBlock_eq_geomSum (repeatBlock n d k) (d * k) r
    _ = (n * geomSum (10 ^ d) k) * geomSum ((10 ^ d) ^ k) r := by
          rw [hbase, repeatBlock_eq_geomSum n d k]
    _ = n * (geomSum (10 ^ d) k * geomSum ((10 ^ d) ^ k) r) := by ring
    _ = n * geomSum (10 ^ d) (k * r) := by
          rw [geomSum_block_product (10 ^ d) k r
            (one_lt_pow' (by norm_num) (by omega : d ≠ 0))]
    _ = repeatBlock n d (k * r) := by
          rw [repeatBlock_eq_geomSum n d (k * r)]

lemma a_eq_zero_iff_candidates_empty (n : ℕ) (hn : n ≠ 0) :
    a n = 0 ↔ {r : ℕ | 0 < r ∧
      (sourceCandidate n (Nat.digits 10 n).length r).Prime} = ∅ := by
  rw [a, if_neg hn]
  change (sInf {r : ℕ | 0 < r ∧
    (sourceCandidate n (Nat.digits 10 n).length r).Prime} = 0) ↔ _
  rw [Nat.sInf_eq_zero]
  have hzero : 0 ∉ {r : ℕ | 0 < r ∧
      (sourceCandidate n (Nat.digits 10 n).length r).Prime} := by simp
  constructor
  · rintro (h | h)
    · exact False.elim (hzero h)
    · exact h
  · intro h
    exact Or.inr h

theorem repeatBlock_zero (n k : ℕ) (hn : 0 < n) (hk : 0 < k)
    (hzero : a n = 0) : a (repeatBlock n (Nat.digits 10 n).length k) = 0 := by
  let d := (Nat.digits 10 n).length
  have hn0 : n ≠ 0 := by omega
  have hdpos : 0 < d := by
    dsimp [d]
    exact List.length_pos_iff_ne_nil.mpr
      (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)
  have hlen : (Nat.digits 10 (repeatBlock n d k)).length = d * k :=
    repeatBlock_digits_length n d rfl k
  have hnew0 : repeatBlock n d k ≠ 0 := by
    intro hz
    rw [hz] at hlen
    simp at hlen
    omega
  have hempty : {s : ℕ | 0 < s ∧ (sourceCandidate n d s).Prime} = ∅ := by
    simpa [d] using (a_eq_zero_iff_candidates_empty n hn0).mp hzero
  apply (a_eq_zero_iff_candidates_empty (repeatBlock n d k) hnew0).mpr
  ext r
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hr, hprime⟩
    have hcomp :
        sourceCandidate (repeatBlock n d k) (Nat.digits 10 (repeatBlock n d k)).length r =
          sourceCandidate n d (k * r) := by
      calc
        sourceCandidate (repeatBlock n d k) (Nat.digits 10 (repeatBlock n d k)).length r =
            repeatBlock (repeatBlock n d k)
              (Nat.digits 10 (repeatBlock n d k)).length r * 10 + 1 :=
                sourceCandidate_eq_repeatBlock _ _ _
        _ = repeatBlock n d (k * r) * 10 + 1 := by
              rw [hlen, repeatBlock_comp n d k r hdpos]
        _ = sourceCandidate n d (k * r) :=
              (sourceCandidate_eq_repeatBlock n d (k * r)).symm
    have hkpos : 0 < k * r := Nat.mul_pos hk hr
    have hmem : k * r ∈ {s : ℕ | 0 < s ∧ (sourceCandidate n d s).Prime} := by
      refine ⟨hkpos, ?_⟩
      rw [← hcomp]
      exact hprime
    rw [hempty] at hmem
    simp at hmem
  · simp

end OEISA086766RepeatClosure
