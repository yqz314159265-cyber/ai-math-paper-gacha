import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos1189N12

def moduli : Finset ℕ := {2, 3, 4, 6, 12}

def residueClasses : Finset (ℕ × ℕ) := {(2, 0), (3, 1), (4, 3), (6, 5), (12, 9)}

/-- The listed classes cover each residue modulo twelve. -/
theorem residue_classes_cover_mod_12 :
    ∀ z ∈ Finset.range 12, ∃ p ∈ residueClasses, z % p.1 = p.2 := by
  decide

/-- Their reciprocal mass is exactly four thirds. -/
theorem reciprocal_sum_eq_four_thirds :
    ∑ m ∈ moduli, (m : ℝ)⁻¹ = 4 / 3 := by
  norm_num [moduli]

/-!
The next five theorems are the exhaustive finite irreducibility check.  Each
omits one modulus and quantifies over every fresh choice of residues for the
remaining four.  Since all moduli divide 12, a covering assignment would cover
each of the twelve representatives, which `decide` checks by kernel reduction.
-/

theorem omit_two_no_assignment :
    ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ z : Fin 12,
        z.val % 3 = r3.val ∨ z.val % 4 = r4.val ∨
        z.val % 6 = r6.val ∨ z.val % 12 = r12.val := by
  decide

theorem omit_three_no_assignment :
    ∀ r2 : Fin 2, ∀ r4 : Fin 4, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ z : Fin 12,
        z.val % 2 = r2.val ∨ z.val % 4 = r4.val ∨
        z.val % 6 = r6.val ∨ z.val % 12 = r12.val := by
  decide

theorem omit_four_no_assignment :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ z : Fin 12,
        z.val % 2 = r2.val ∨ z.val % 3 = r3.val ∨
        z.val % 6 = r6.val ∨ z.val % 12 = r12.val := by
  decide

theorem omit_six_no_assignment :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r12 : Fin 12,
      ¬ ∀ z : Fin 12,
        z.val % 2 = r2.val ∨ z.val % 3 = r3.val ∨
        z.val % 4 = r4.val ∨ z.val % 12 = r12.val := by
  decide

theorem omit_twelve_no_assignment :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r6 : Fin 6,
      ¬ ∀ z : Fin 12,
        z.val % 2 = r2.val ∨ z.val % 3 = r3.val ∨
        z.val % 4 = r4.val ∨ z.val % 6 = r6.val := by
  decide

/-! The same facts stated as failure to cover all natural numbers. -/

theorem omit_two_no_nat_cover :
    ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ n : ℕ,
        n % 3 = r3.val ∨ n % 4 = r4.val ∨
        n % 6 = r6.val ∨ n % 12 = r12.val := by
  intro r3 r4 r6 r12 h
  apply omit_two_no_assignment r3 r4 r6 r12
  intro z
  exact h z.val

theorem omit_three_no_nat_cover :
    ∀ r2 : Fin 2, ∀ r4 : Fin 4, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ n : ℕ,
        n % 2 = r2.val ∨ n % 4 = r4.val ∨
        n % 6 = r6.val ∨ n % 12 = r12.val := by
  intro r2 r4 r6 r12 h
  apply omit_three_no_assignment r2 r4 r6 r12
  intro z
  exact h z.val

theorem omit_four_no_nat_cover :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r6 : Fin 6, ∀ r12 : Fin 12,
      ¬ ∀ n : ℕ,
        n % 2 = r2.val ∨ n % 3 = r3.val ∨
        n % 6 = r6.val ∨ n % 12 = r12.val := by
  intro r2 r3 r6 r12 h
  apply omit_four_no_assignment r2 r3 r6 r12
  intro z
  exact h z.val

theorem omit_six_no_nat_cover :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r12 : Fin 12,
      ¬ ∀ n : ℕ,
        n % 2 = r2.val ∨ n % 3 = r3.val ∨
        n % 4 = r4.val ∨ n % 12 = r12.val := by
  intro r2 r3 r4 r12 h
  apply omit_six_no_assignment r2 r3 r4 r12
  intro z
  exact h z.val

theorem omit_twelve_no_nat_cover :
    ∀ r2 : Fin 2, ∀ r3 : Fin 3, ∀ r4 : Fin 4, ∀ r6 : Fin 6,
      ¬ ∀ n : ℕ,
        n % 2 = r2.val ∨ n % 3 = r3.val ∨
        n % 4 = r4.val ∨ n % 6 = r6.val := by
  intro r2 r3 r4 r6 h
  apply omit_twelve_no_assignment r2 r3 r4 r6
  intro z
  exact h z.val

end Erdos1189N12
