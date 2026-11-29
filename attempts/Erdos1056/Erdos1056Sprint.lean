import Mathlib.Tactic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Factorial

/-!
Self-contained finite instance for Erdős Problem 1056.

Source notice: the upstream source is `FormalConjectures/ErdosProblems/1056.lean`
at https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1056.lean,
SHA-256 `85EDDA291CE75626334CCFABAC451904C33D07B56C6003060310ECD2881E645B`.
The definition below copies its `AllModProdEqualsOne` definition verbatim so
this sprint module depends only on Mathlib and can be built in this repository.
-/

namespace Erdos1056Sprint

def AllModProdEqualsOne (p : ℕ) {k : ℕ} (boundaries : Fin (k + 1) → ℕ) : Prop :=
  ∀ i : Fin k,
    (∏ n ∈ Finset.Ico (boundaries i.castSucc) (boundaries (i.castSucc + 1)), n) ≡ 1 [MOD p]

/-- The exact proposition carried by the upstream `erdos_1056` theorem. -/
def originalProblem1056 : Prop :=
  ∀ k ≥ 2, ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (k + 1) → ℕ)
    (_ : StrictMono boundaries), AllModProdEqualsOne p boundaries

/-- Factorial quotient identity for the half-open interval convention. -/
theorem factorial_interval_identity {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (b - 1).factorial = (a - 1).factorial * (∏ n ∈ Finset.Ico a b, n) := by
  rw [← Finset.prod_Ico_id_eq_factorial (b - 1), ← Finset.prod_Ico_id_eq_factorial (a - 1)]
  simpa [Nat.sub_add_cancel ha, Nat.sub_add_cancel (by omega : 1 ≤ b)] using
    (Finset.prod_Ico_consecutive (fun n : ℕ => n) (by omega) (by omega)).symm

/--
For a prime modulus and endpoints in `[1,p]`, a consecutive interval has
product `1 mod p` exactly when its endpoint factorials agree modulo `p`.
-/
theorem intervalProduct_one_iff_factorial_modEq {p a b : ℕ}
    (hp : p.Prime) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p) :
    (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] ↔
      (b - 1).factorial ≡ (a - 1).factorial [MOD p] := by
  have hid := factorial_interval_identity (a := a) (b := b) ha (le_of_lt hab)
  have hcop : Nat.gcd p (Nat.factorial (a - 1)) = 1 :=
    hp.coprime_factorial_of_lt (by omega : a - 1 < p)
  constructor
  · intro h
    have hmul : (a - 1).factorial * (∏ n ∈ Finset.Ico a b, n) ≡
        (a - 1).factorial * 1 [MOD p] := h.mul_left (a - 1).factorial
    rw [hid]
    simpa using hmul
  · intro h
    have hmul : (a - 1).factorial * (∏ n ∈ Finset.Ico a b, n) ≡
        (a - 1).factorial * 1 [MOD p] := by
      rw [← hid]
      simpa using h
    exact Nat.ModEq.cancel_left_of_coprime hcop hmul

theorem k4_witness :
    AllModProdEqualsOne 17 ![1, 2, 6, 12, 16] := by
  unfold AllModProdEqualsOne
  decide

theorem k4_prime : Nat.Prime 17 := by
  norm_num

theorem k4_strictMono : StrictMono (![1, 2, 6, 12, 16] : Fin 5 → ℕ) := by
  decide

theorem k4_instance :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (4 + 1) → ℕ)
      (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  exact ⟨17, k4_prime, ![1, 2, 6, 12, 16], k4_strictMono, k4_witness⟩

theorem interval_one {p a b : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ p)
    (hfac : Nat.ModEq p (b - 1).factorial (a - 1).factorial) :
    (∏ n ∈ Finset.Ico a b, n) ≡ 1 [MOD p] :=
  (intervalProduct_one_iff_factorial_modEq hp ha hab hb).2 hfac

theorem prime71 : Nat.Prime 71 := by
  norm_num

def k6Boundaries : Fin 7 → ℕ := ![8, 10, 20, 52, 62, 64, 71]

theorem k6_boundaries_strictMono : StrictMono k6Boundaries := by
  decide

theorem k6_witness :
    AllModProdEqualsOne 71 k6Boundaries := by
  unfold AllModProdEqualsOne
  intro i
  fin_cases i
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 8 10, n) 1
    exact interval_one (p := 71) (a := 8) (b := 10) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 10 20, n) 1
    exact interval_one (p := 71) (a := 10) (b := 20) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 20 52, n) 1
    exact interval_one (p := 71) (a := 20) (b := 52) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 52 62, n) 1
    exact interval_one (p := 71) (a := 52) (b := 62) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 62 64, n) 1
    exact interval_one (p := 71) (a := 62) (b := 64) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])
  · change Nat.ModEq 71 (∏ n ∈ Finset.Ico 64 71, n) 1
    exact interval_one (p := 71) (a := 64) (b := 71) prime71
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [Nat.ModEq])

theorem k6_instance :
    ∃ (p : ℕ) (_ : p.Prime) (boundaries : Fin (6 + 1) → ℕ)
      (_ : StrictMono boundaries),
      AllModProdEqualsOne p boundaries := by
  exact ⟨71, prime71, k6Boundaries, k6_boundaries_strictMono, k6_witness⟩

end Erdos1056Sprint
