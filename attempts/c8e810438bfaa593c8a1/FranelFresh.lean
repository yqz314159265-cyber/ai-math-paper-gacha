import FranelSource
import Mathlib.Tactic

open Finset

namespace OeisA242174

/-- A prime appears in term n and in none of the earlier positive-index terms. -/
def FreshPrime (r n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ franel r n ∧ ∀ k, 1 ≤ k → k < n → ¬ p ∣ franel r k

theorem franel_pos (r n : ℕ) : 0 < franel r n := by
  have h := Finset.single_le_sum (f := fun k => n.choose k ^ r)
    (s := Finset.range (n+1)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.zero_lt_succ n))
  exact lt_of_lt_of_le Nat.zero_lt_one (by simpa [franel] using h)

theorem primitive_ne_one_iff {r n : ℕ} (hn : 0 < n) :
    primitivePrimeDivisorFranel r n ≠ 1 ↔ ∃ p, FreshPrime r n p := by
  let candidates := ((franel r n).primeFactorsList.filter fun p =>
    (List.range' 1 (n-1)).all fun k => !(p ∣ franel r k))
  have hmem (p : ℕ) : p ∈ candidates ↔ FreshPrime r n p := by
    simp only [candidates, List.mem_filter, Nat.mem_primeFactorsList (franel_pos r n).ne',
      List.all_eq_true, List.mem_range'_1, Bool.not_eq_true', decide_eq_false_iff_not,
      FreshPrime]
    have hadd : 1 + (n - 1) = n := by omega
    rw [hadd]
    tauto
  change candidates.head?.getD 1 ≠ 1 ↔ _
  cases h : candidates with
  | nil =>
      simp only [List.head?_nil, Option.getD_none, ne_self_iff_false, false_iff]
      rintro ⟨p, hp⟩
      have hm := (hmem p).2 hp
      simp [h] at hm
  | cons p ps =>
      have hp : FreshPrime r n p := (hmem p).1 (by simp [h])
      exact ⟨fun _ => ⟨p, hp⟩, fun _ => hp.1.ne_one⟩

/-- A local Lucas congruence suffices to bound the first occurrence of p.
Only the two smaller indices n mod p and n / p are needed. -/
theorem index_lt_fresh_prime_of_digit_congruence {r n p : ℕ} (hf : FreshPrime r n p)
    (hLucas : franel r n ≡ franel r (n % p) * franel r (n / p) [MOD p]) :
    n < p := by
  by_contra h
  have hpn : p ≤ n := by omega
  have hzero : franel r (n % p) * franel r (n / p) ≡ 0 [MOD p] :=
    hLucas.symm.trans (Nat.modEq_zero_iff_dvd.2 hf.2.1)
  rcases hf.1.dvd_mul.mp (Nat.modEq_zero_iff_dvd.mp hzero) with hrem | hdiv
  · have hrn : n % p < n := (Nat.mod_lt n hf.1.pos).trans_le hpn
    by_cases hz : n % p = 0
    · have h1 : p ∣ 1 := by simpa [hz, franel] using hrem
      exact hf.1.ne_one (Nat.dvd_one.mp h1)
    · exact hf.2.2 _ (by omega) hrn hrem
  · have hn : 0 < n := lt_of_lt_of_le hf.1.pos hpn
    exact hf.2.2 _ (Nat.div_pos hpn hf.1.pos) (Nat.div_lt_self hn hf.1.one_lt) hdiv

end OeisA242174
