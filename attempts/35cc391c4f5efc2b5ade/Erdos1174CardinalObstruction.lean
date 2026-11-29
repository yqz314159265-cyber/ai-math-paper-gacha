import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Sym.Sym2
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic

/-!
Scratch formalization of the locked statement of Erdős Problem 1174(i),
followed by a cardinal obstruction. A candidate graph cannot have its vertex
type inject into the set of binary sequences indexed by `ℕ`.
-/

namespace Erdos1174Study

open scoped Classical

/-- The exact existential proposition in the pinned source theorem. -/
def erdos1174PartIStatement : Prop :=
  ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
    ∀ c : Sym2 V → ℕ, ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)

private theorem exists_coordinate_ne {a b : ℕ → Bool} (h : a ≠ b) :
    ∃ i, a i ≠ b i := by
  by_contra hnone
  apply h
  funext i
  by_contra hne
  exact hnone ⟨i, hne⟩

/-- First coordinate at which two binary sequences differ; equal sequences
receive the harmless default color zero. -/
noncomputable def firstDifference (a b : ℕ → Bool) : ℕ :=
  if h : a = b then 0 else Nat.find (exists_coordinate_ne h)

private theorem firstDifference_comm (a b : ℕ → Bool) :
    firstDifference a b = firstDifference b a := by
  unfold firstDifference
  by_cases h : a = b
  · subst b
    simp
  · have hs : b ≠ a := Ne.symm h
    simp only [dif_neg h, dif_neg hs]
    apply Nat.le_antisymm
    · exact Nat.find_min' (exists_coordinate_ne h)
        (Nat.find_spec (exists_coordinate_ne hs)).symm
    · exact Nat.find_min' (exists_coordinate_ne hs)
        (Nat.find_spec (exists_coordinate_ne h)).symm

private theorem firstDifference_spec {a b : ℕ → Bool} (h : a ≠ b) :
    a (firstDifference a b) ≠ b (firstDifference a b) := by
  unfold firstDifference
  rw [dif_neg h]
  exact Nat.find_spec (exists_coordinate_ne h)

/-- The first-difference coloring on unordered pairs. -/
noncomputable def firstDifferenceColor {V : Type} (f : V → ℕ → Bool) :
    Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y => firstDifference (f x) (f y),
    fun x y => firstDifference_comm (f x) (f y)⟩

/-- Any graph whose every countable coloring has a monochromatic triangle
cannot have an injective vertex map into binary sequences. -/
theorem no_binary_sequence_injection
    {V : Type} (G : SimpleGraph V)
    (hcolor : ∀ c : Sym2 V → ℕ, ∃ x y z : V,
      G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
      c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z))
    (f : V → ℕ → Bool) : ¬ Function.Injective f := by
  intro hinj
  let c := firstDifferenceColor f
  obtain ⟨x, y, z, hxy, hyz, hxz, hxyyz, hyzxz⟩ := hcolor c
  have hxy' : x ≠ y := hxy.ne
  have hyz' : y ≠ z := hyz.ne
  have hxz' : x ≠ z := hxz.ne
  have hfx : f x ≠ f y := fun heq => hxy' (hinj heq)
  have hfy : f y ≠ f z := fun heq => hyz' (hinj heq)
  have hfxz : f x ≠ f z := fun heq => hxz' (hinj heq)
  have hxyyz' : firstDifference (f x) (f y) =
      firstDifference (f y) (f z) := by
    simpa [c, firstDifferenceColor] using hxyyz
  have hyzxz' : firstDifference (f y) (f z) =
      firstDifference (f x) (f z) := by
    simpa [c, firstDifferenceColor] using hyzxz
  let i := firstDifference (f x) (f y)
  have hbitxy : f x i ≠ f y i := by
    simpa [i] using firstDifference_spec hfx
  have hbit_yz : f y i ≠ f z i := by
    simpa [i, hxyyz'.symm] using firstDifference_spec hfy
  have hbitxz : f x i ≠ f z i := by
    simpa [i, hyzxz'.symm.trans hxyyz'.symm] using firstDifference_spec hfxz
  cases hxi : f x i <;> cases hyi : f y i <;> cases hzi : f z i <;>
    simp_all

/-- The selected graph in the pinned existential statement therefore has no
injection of its vertex type into `ℕ → Bool`. -/
theorem erdos1174PartI_forces_no_injection
    (h : erdos1174PartIStatement) :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      (∀ c : Sym2 V → ℕ, ∃ x y z : V,
        G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
        c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)) ∧
      ∀ f : V → ℕ → Bool, ¬ Function.Injective f := by
  obtain ⟨V, G, hfree, hcolor⟩ := h
  exact ⟨V, G, hfree, hcolor, fun f => no_binary_sequence_injection G hcolor f⟩

private theorem mk_binarySequences_eq_continuum :
    Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
  rw [Cardinal.mk_pi, Cardinal.prod_const' ℕ (Cardinal.mk Bool),
    Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.continuum]

/-- Cardinal form of the first-difference obstruction: a witness graph for
part (i) must have strictly more than continuum many vertices. -/
theorem erdos1174PartI_vertex_card_gt_continuum
    (h : erdos1174PartIStatement) :
    ∃ (V : Type) (G : SimpleGraph V), G.CliqueFree 4 ∧
      (∀ c : Sym2 V → ℕ, ∃ x y z : V,
        G.Adj x y ∧ G.Adj y z ∧ G.Adj x z ∧
        c s(x, y) = c s(y, z) ∧ c s(y, z) = c s(x, z)) ∧
      Cardinal.continuum < Cardinal.mk V := by
  obtain ⟨V, G, hfree, hcolor⟩ := h
  have hno : ∀ f : V → ℕ → Bool, ¬ Function.Injective f :=
    fun f => no_binary_sequence_injection G hcolor f
  have hnotle : ¬ Cardinal.mk V ≤ Cardinal.continuum := by
    intro hle
    have hle' : Cardinal.mk V ≤ Cardinal.mk (ℕ → Bool) := by
      rw [mk_binarySequences_eq_continuum]
      exact hle
    obtain ⟨e⟩ := (Cardinal.le_def V (ℕ → Bool)).mp hle'
    exact hno e e.injective
  exact ⟨V, G, hfree, hcolor, lt_of_not_ge hnotle⟩

end Erdos1174Study
