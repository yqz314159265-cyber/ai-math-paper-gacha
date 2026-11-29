import FranelSource
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset Nat

namespace OeisA242174

private theorem sum_range_blocks {M : Type*} [AddCommMonoid M] (f : ℕ → M) (rows p : ℕ) :
    (∑ k ∈ range (rows*p), f k) =
        ∑ b ∈ range rows, ∑ a ∈ range p, f (b*p+a) := by
  induction rows with
  | zero => simp
  | succ rows ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem franel_full_range {r n m : ℕ} (hr : 0 < r) (hnm : n + 1 ≤ m) :
    (∑ k ∈ range m, n.choose k ^ r) = franel r n := by
  classical
  rw [franel]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k hk hnot
    have hkn : n < k := by
      have hk' : n + 1 ≤ k := by
        simpa only [Finset.mem_range, not_lt] using hnot
      omega
    simp [Nat.choose_eq_zero_of_lt hkn, zero_pow hr.ne']

/-- Lucas factorization of Franel sums for one base-`p` digit. -/
theorem franel_modEq_lucas {p r n : ℕ} (hp : p.Prime) (hr : 0 < r) :
    franel r n ≡ franel r (n % p) * franel r (n / p) [MOD p] := by
  classical
  let s := n % p
  let q := n / p
  let : Fact p.Prime := ⟨hp⟩
  have hp0 : 0 < p := hp.pos
  have hs : s < p := Nat.mod_lt _ hp0
  have hnrep : n = s + p * q := by
    dsimp [s, q]
    exact (Nat.mod_add_div n p).symm
  have hlen : n + 1 ≤ (q + 1) * p := by
    rw [hnrep]
    nlinarith [hs]
  have hfull := franel_full_range (r := r) (n := n) (m := (q + 1) * p) hr hlen
  have hsumCast :
      (∑ k ∈ range ((q + 1) * p), (n.choose k ^ r : ℕ) : ZMod p) =
        (franel r n : ZMod p) := by
    simpa only [franel, Nat.cast_sum, Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : ZMod p)) hfull
  have hterm (b a : ℕ) (ha : a < p) :
      ((n.choose (b * p + a) ^ r : ℕ) : ZMod p) =
        (s.choose a : ZMod p) ^ r * (q.choose b : ZMod p) ^ r := by
    have hLucas :
        n.choose (b * p + a) ≡ s.choose a * q.choose b [MOD p] := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
        (n := n) (k := b * p + a) (p := p)
      have hdiv : (a + p * b) / p = b := by
        rw [Nat.mul_comm p b, Nat.add_mul_div_right _ _ hp0]
        simp [Nat.div_eq_of_lt ha]
      simpa [s, q, Nat.add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt ha,
        Nat.add_mul_div_left, Nat.add_comm, Nat.mul_comm, Nat.mul_left_comm,
        Nat.mul_assoc, hdiv] using h
    have hpw := hLucas.pow r
    have heq := (ZMod.natCast_eq_natCast_iff _ _ p).2 hpw
    simpa [Nat.mul_pow, Nat.cast_pow, Nat.cast_mul] using heq
  have hrect :
      (∑ b ∈ range (q + 1), ∑ a ∈ range p,
        ((n.choose (b * p + a) ^ r : ℕ) : ZMod p)) =
      (∑ b ∈ range (q + 1), ∑ a ∈ range p,
        (s.choose a : ZMod p) ^ r * (q.choose b : ZMod p) ^ r) := by
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro a ha
    exact hterm b a (Finset.mem_range.mp ha)
  have hindex :
      (∑ k ∈ range ((q + 1) * p), (n.choose k ^ r : ℕ) : ZMod p) =
        ∑ b ∈ range (q + 1), ∑ a ∈ range p,
          ((n.choose (b * p + a) ^ r : ℕ) : ZMod p) := by
    exact sum_range_blocks (fun k => ((n.choose k ^ r : ℕ) : ZMod p)) (q+1) p
  have hA :
      (∑ a ∈ range p, (s.choose a : ZMod p) ^ r) = (franel r s : ZMod p) := by
    have hs1 : s + 1 ≤ p := Nat.succ_le_of_lt hs
    simp only [franel, Nat.cast_sum, Nat.cast_pow]
    symm
    apply Finset.sum_subset
    · intro a ha
      simp only [Finset.mem_range] at ha ⊢
      omega
    · intro a ha hnot
      have has : s < a := by
        have ha' : s + 1 ≤ a := by
          simpa only [Finset.mem_range, not_lt] using hnot
        omega
      simp [Nat.choose_eq_zero_of_lt has, zero_pow hr.ne']
  have hB : (∑ b ∈ range (q + 1), (q.choose b : ZMod p) ^ r) =
      (franel r q : ZMod p) := by
    simp only [franel, Nat.cast_sum, Nat.cast_pow]
  have hfactor :
      (∑ b ∈ range (q + 1), ∑ a ∈ range p,
        (s.choose a : ZMod p) ^ r * (q.choose b : ZMod p) ^ r) =
      (franel r s : ZMod p) * (franel r q : ZMod p) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_mul_sum, hA, hB]
  have hmain : (franel r n : ZMod p) =
      (franel r s : ZMod p) * (franel r q : ZMod p) := by
    calc
      (franel r n : ZMod p) =
          (∑ k ∈ range ((q + 1) * p), (n.choose k ^ r : ℕ) : ZMod p) := hsumCast.symm
      _ = ∑ b ∈ range (q + 1), ∑ a ∈ range p,
          ((n.choose (b * p + a) ^ r : ℕ) : ZMod p) := hindex
      _ = ∑ b ∈ range (q + 1), ∑ a ∈ range p,
          (s.choose a : ZMod p) ^ r * (q.choose b : ZMod p) ^ r := hrect
      _ = (franel r s : ZMod p) * (franel r q : ZMod p) := hfactor
  apply (ZMod.natCast_eq_natCast_iff _ _ p).1
  simpa [s, q, Nat.cast_mul] using hmain

end OeisA242174
