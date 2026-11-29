import FranelSource
import FranelFresh
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open Finset

namespace OeisA242174

/-- Product of all earlier positive-index Franel terms. -/
def franelPreviousProduct (r n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 (n - 1), franel r k

/-- A finite certificate for a divisor having no common prime factor with any
previous term. -/
def HasCoprimeDivisorWitness (r n d : ℕ) : Prop :=
  1 < d ∧ d ∣ franel r n ∧ ∀ k, 1 ≤ k → k < n → Nat.Coprime d (franel r k)

/-- Computable form of a coprime-divisor certificate. -/
def franelCoprimeDivisorCheck (r n d : ℕ) : Bool :=
  decide (1 < d) && decide (d ∣ franel r n) &&
    (List.range' 1 (n - 1)).all (fun k => decide (Nat.Coprime d (franel r k)))

/-- Soundness of the Boolean certificate. -/
theorem franelCoprimeDivisorCheck_sound {r n d : ℕ}
    (h : franelCoprimeDivisorCheck r n d = true) : HasCoprimeDivisorWitness r n d := by
  have h' := h
  simp only [franelCoprimeDivisorCheck, Bool.and_eq_true, List.all_eq_true] at h'
  rcases h' with ⟨⟨hd, hdiv⟩, hall⟩
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hdiv, ?_⟩
  intro k hk1 hkn
  have hmem : k ∈ List.range' 1 (n - 1) := by
    simp only [List.mem_range'_1]
    have hadd : 1 + (n - 1) = n := by omega
    rw [hadd]
    exact ⟨hk1, hkn⟩
  exact of_decide_eq_true (hall k hmem)

/-- A nontrivial divisor coprime to the previous product supplies a fresh
prime divisor, chosen as the least prime factor of that divisor. -/
theorem primitive_ne_one_of_coprime_divisor
    {r n d : ℕ} (hn : 0 < n)
    (hd : 1 < d) (hdiv : d ∣ franel r n)
    (hcop : Nat.Coprime d (franelPreviousProduct r n)) :
    primitivePrimeDivisorFranel r n ≠ 1 := by
  have hdne : d ≠ 1 := by omega
  let p := d.minFac
  have hp : p.Prime := Nat.minFac_prime hdne
  have hpd : p ∣ d := Nat.minFac_dvd d
  have hnotprod : ¬ p ∣ franelPreviousProduct r n := by
    intro hprod
    have hg : p ∣ Nat.gcd d (franelPreviousProduct r n) := Nat.dvd_gcd hpd hprod
    change Nat.gcd d (franelPreviousProduct r n) = 1 at hcop
    rw [hcop] at hg
    exact hp.not_dvd_one hg
  have hfresh : FreshPrime r n p := by
    refine ⟨hp, dvd_trans hpd hdiv, ?_⟩
    intro k hk1 hkn hpk
    apply hnotprod
    exact dvd_trans hpk (Finset.dvd_prod_of_mem _
      (Finset.mem_Icc.mpr ⟨hk1, by omega⟩))
  exact (primitive_ne_one_iff hn).2 ⟨p, hfresh⟩

/-- A pointwise coprime-divisor witness gives the corresponding primitive
prime-divisor value different from one. -/
theorem primitive_ne_one_of_divisorCheck
    {r n d : ℕ} (hn : 0 < n)
    (h : franelCoprimeDivisorCheck r n d = true) :
    primitivePrimeDivisorFranel r n ≠ 1 := by
  have hw := franelCoprimeDivisorCheck_sound h
  have hcop : Nat.Coprime d (franelPreviousProduct r n) := by
    rw [franelPreviousProduct, Nat.coprime_prod_right_iff]
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkupper⟩
    exact hw.2.2 k hk1 (by omega)
  exact primitive_ne_one_of_coprime_divisor hn hw.1 hw.2.1 hcop

/-- A generated list of `(n,d)` rows for one fixed order. -/
def franelCoprimeRowsCheck (r : ℕ) (rows : List (ℕ × ℕ)) : Bool :=
  rows.all (fun nd => franelCoprimeDivisorCheck r nd.1 nd.2)

/-- Extract any checked row from a verified finite list. -/
theorem franelCoprimeRowsCheck_sound {r : ℕ} {rows : List (ℕ × ℕ)}
    (hrows : franelCoprimeRowsCheck r rows = true) {n d : ℕ}
    (hmem : (n, d) ∈ rows) : franelCoprimeDivisorCheck r n d = true := by
  have hall := (List.all_eq_true.mp hrows) (n, d) hmem
  simpa using hall

end OeisA242174
