import Mathlib.Data.Nat.Totient
import Mathlib.Tactic
import Mathlib.Data.Nat.Squarefree

/-!
Finite arithmetic reduction used in the nonsquarefree branch of A051903.

The source argument obtains `p^(e-1) ∣ e` from the totient and exact prime
power divisibilities. This module isolates that final step and connects the
exponent `e` to the maximum multiplicity `OeisA51903.a n`.
-/

/- Original definition: Formal Conjectures Authors, Apache-2.0. -/
namespace OeisA51903
def a (n : ℕ) : ℕ :=
  (n.primeFactorsList.map (n.primeFactorsList.count ·)).foldr max 0

/-- The question posed by Thomas Ordowski, with its strict lower bound. -/
def Original : Prop :=
  ∃ n : ℕ, 4 < n ∧ ¬ n.Prime ∧ n.totient ∣ (n - a n)

end OeisA51903

namespace OeisA51903Sprint

theorem prime_pow_pred_dvd_exponent
    {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hdiv : p ^ (e - 1) ∣ e) : p = 2 ∧ e = 2 := by
  have hpos : 0 < e := by omega
  have hle : p ^ (e - 1) ≤ e := Nat.le_of_dvd hpos hdiv
  by_cases hlarge : 3 ≤ e
  · have hmul : 2 * (e - 1) ≤ 2 ^ (e - 1) :=
      Nat.mul_le_pow (by decide : 2 ≠ 1) (e - 1)
    have hstrict : e < 2 * (e - 1) := by omega
    have hpow : 2 ^ (e - 1) ≤ p ^ (e - 1) :=
      Nat.pow_le_pow_left hp.two_le (e - 1)
    omega
  · have heq : e = 2 := by omega
    subst e
    have hpdiv : p ∣ 2 := by simpa using hdiv
    have hple : p ≤ 2 := Nat.le_of_dvd (by norm_num : 0 < 2) hpdiv
    exact ⟨Nat.le_antisymm hple hp.two_le, rfl⟩

theorem foldr_max_mem_of_ne_nil (l : List ℕ) (hl : l ≠ []) :
    l.foldr max 0 ∈ l := by
  suffices h : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l by
    exact h l hl
  intro xs
  induction xs with
  | nil => intro hn; contradiction
  | cons x xs ih =>
    intro _
    cases xs with
    | nil => simp
    | cons y ys =>
      have ht : (y :: ys).foldr max 0 ∈ y :: ys := ih (by simp)
      change max x ((y :: ys).foldr max 0) ∈ x :: y :: ys
      rcases le_total x ((y :: ys).foldr max 0) with hxy | hyx
      · rw [max_eq_right hxy]
        exact List.mem_cons_of_mem x ht
      · rw [max_eq_left hyx]
        exact List.mem_cons_self

theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.le_max_left _ _
    · exact (ih hx).trans (Nat.le_max_right _ _)

theorem maxExponent_ge_two_of_not_squarefree
    {n : ℕ} (hn : 1 < n) (hsf : ¬ Squarefree n) :
    2 ≤ OeisA51903.a n := by
  have hn0 : n ≠ 0 := by omega
  have hnotdup : ¬ n.primeFactorsList.Nodup := by
    intro hdup
    exact hsf ((Nat.squarefree_iff_nodup_primeFactorsList hn0).2 hdup)
  have hcount := (List.nodup_iff_count_le_one).not.mp hnotdup
  push Not at hcount
  obtain ⟨p, hpcount⟩ := hcount
  have hpmem : p ∈ n.primeFactorsList :=
    (List.count_pos_iff).mp (by omega)
  have hle : n.primeFactorsList.count p ≤ OeisA51903.a n := by
    unfold OeisA51903.a
    apply le_foldr_max_of_mem
    exact List.mem_map.mpr ⟨p, hpmem, rfl⟩
  omega

theorem maxExponent_is_prime_factor_count
    {n : ℕ} (hn : 1 < n) :
    ∃ p, p.Prime ∧ n.primeFactorsList.count p = OeisA51903.a n := by
  have hlist : n.primeFactorsList ≠ [] :=
    (Nat.primeFactorsList_ne_nil n).2 hn
  have hcounts :
      (n.primeFactorsList.map (n.primeFactorsList.count ·)) ≠ [] := by
    simp [hlist]
  have hmem :
      (n.primeFactorsList.map (n.primeFactorsList.count ·)).foldr max 0 ∈
        n.primeFactorsList.map (n.primeFactorsList.count ·) :=
    foldr_max_mem_of_ne_nil _ hcounts
  have hamem : OeisA51903.a n ∈
      n.primeFactorsList.map (n.primeFactorsList.count ·) := by
    simpa [OeisA51903.a] using hmem
  obtain ⟨p, hp, hcount⟩ := List.mem_map.mp hamem
  exact ⟨p, Nat.prime_of_mem_primeFactorsList hp, hcount⟩

theorem nonsquarefree_max_exponent_factor_forced_two
    {n p : ℕ} (hn : 1 < n) (hsf : ¬ Squarefree n)
    (hp : p.Prime)
    (hdiv : p ^ (OeisA51903.a n - 1) ∣ OeisA51903.a n) :
    p = 2 ∧ OeisA51903.a n = 2 := by
  exact prime_pow_pred_dvd_exponent hp
    (maxExponent_ge_two_of_not_squarefree hn hsf) hdiv

end OeisA51903Sprint
