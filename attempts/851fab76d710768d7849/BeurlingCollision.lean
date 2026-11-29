import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- The definition of beurlingInteger is from the Formal Conjectures Authors,
Apache-2.0, FormalConjecturesForMathlib/NumberTheory/BeurlingPrimes.lean,
revision ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8. -/
namespace Erdos951Boundary

def beurlingInteger (a : ℕ → ℝ) (k : ℕ →₀ ℕ) : ℝ := k.prod fun x y ↦ (a x) ^ y

theorem beurlingInteger_add (a : ℕ → ℝ) (f g : ℕ →₀ ℕ) :
    beurlingInteger a (f + g) = beurlingInteger a f * beurlingInteger a g := by
  unfold beurlingInteger
  exact Finsupp.prod_add_index'
    (fun _ => by simp)
    (fun _ m n => by exact pow_add (a _) m n)

theorem duplicate_value
    (a : ℕ → ℝ) (ha0 : a 0 = 2) (ha2 : a 2 = 4)
    (k : ℕ →₀ ℕ) :
    beurlingInteger a (k + Finsupp.single 0 2) =
      beurlingInteger a (k + Finsupp.single 2 1) := by
  have h0 : beurlingInteger a (Finsupp.single 0 2 : ℕ →₀ ℕ) = 4 := by
    norm_num [beurlingInteger, ha0]
  have h2 : beurlingInteger a (Finsupp.single 2 1 : ℕ →₀ ℕ) = 4 := by
    simp [beurlingInteger, ha2]
  rw [beurlingInteger_add, beurlingInteger_add, h0, h2]

theorem exponent_vectors_ne (k : ℕ →₀ ℕ) :
    k + Finsupp.single 0 2 ≠ k + Finsupp.single 2 1 := by
  intro h
  have h0 := congrArg (fun f : ℕ →₀ ℕ => f 0) h
  simp at h0

theorem collision
    (a : ℕ → ℝ) (ha0 : a 0 = 2) (ha2 : a 2 = 4)
    (k : ℕ →₀ ℕ) :
    k + Finsupp.single 0 2 ≠ k + Finsupp.single 2 1 ∧
      beurlingInteger a (k + Finsupp.single 0 2) =
        beurlingInteger a (k + Finsupp.single 2 1) :=
  ⟨exponent_vectors_ne k, duplicate_value a ha0 ha2 k⟩

theorem collision_below (a : ℕ → ℝ) (ha0 : a 0 = 2) (ha2 : a 2 = 4)
    (k : ℕ →₀ ℕ) (x : ℝ) (h : beurlingInteger a k ≤ x / 4) :
    k + Finsupp.single 0 2 ≠ k + Finsupp.single 2 1 ∧
      beurlingInteger a (k + Finsupp.single 0 2) ≤ x ∧
      beurlingInteger a (k + Finsupp.single 2 1) ≤ x := by
  have heq := duplicate_value a ha0 ha2 k
  have h4 : beurlingInteger a (Finsupp.single 2 1 : ℕ →₀ ℕ) = 4 := by
    simp [beurlingInteger, ha2]
  have hbound : beurlingInteger a (k + Finsupp.single 2 1) ≤ x := by
    rw [beurlingInteger_add, h4]
    linarith
  exact ⟨exponent_vectors_ne k, heq.trans_le hbound, hbound⟩

/-- The first member of the collision pair, as a map on baseline vectors. -/
noncomputable def squareAtZero (k : ℕ →₀ ℕ) : ℕ →₀ ℕ := k + Finsupp.single 0 2

/-- The second member of the collision pair, as a map on baseline vectors. -/
noncomputable def oneAtTwo (k : ℕ →₀ ℕ) : ℕ →₀ ℕ := k + Finsupp.single 2 1

theorem translate_injective (c : ℕ →₀ ℕ) :
    Function.Injective (fun k : ℕ →₀ ℕ => k + c) := by
  intro k l h
  exact add_right_cancel h

/--
On any finite baseline set whose vectors have zero at coordinate 2, the two
collision constructions produce disjoint sets, each with the baseline's
cardinality. Thus there are exactly twice as many distinct exponent vectors.
-/
theorem card_two_witness_families (B : Finset (ℕ →₀ ℕ))
    (hzero : ∀ k ∈ B, k 2 = 0) :
    (B.image squareAtZero ∪ B.image oneAtTwo).card = 2 * B.card := by
  have hsq : Set.InjOn squareAtZero (↑B : Set (ℕ →₀ ℕ)) := (translate_injective _).injOn
  have hone : Set.InjOn oneAtTwo (↑B : Set (ℕ →₀ ℕ)) := (translate_injective _).injOn
  have hdis : Disjoint (B.image squareAtZero) (B.image oneAtTwo) := by
    apply Finset.disjoint_left.mpr
    intro v hv0 hv2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv0
    obtain ⟨l, hl, heq⟩ := Finset.mem_image.mp hv2
    have hcoord := congrArg (fun f : ℕ →₀ ℕ => f 2) heq
    simp [squareAtZero, oneAtTwo, hzero k hk, hzero l hl] at hcoord
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_iff.mpr hsq,
    Finset.card_image_iff.mpr hone]
  omega

end Erdos951Boundary
