import FiniteColoring
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic

/-!
Exact finite bad-event counts for a line system.  The high-intersection event
is covered by choosing a 1001-subset of zero-colored points; the zero-event is
counted by splitting functions into line and off-line coordinates.
-/

noncomputable section

namespace Green68FiniteColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Colorings that are zero on every point of `S`, represented as a finset of
all colorings. -/
def zeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q) :
    Finset (V → Fin q) :=
  (Finset.univ : Finset {f : V → Fin q // ∀ x ∈ S, f x = (⟨0, hq⟩ : Fin q)}).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_zeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q)
    (f : V → Fin q) :
    f ∈ zeroOnColorings S q hq ↔ ∀ x ∈ S, f x = (⟨0, hq⟩ : Fin q) := by
  classical
  constructor
  · intro hf
    rcases Finset.mem_map.mp hf with ⟨g, hg, hgf⟩
    subst f
    exact g.property
  · intro hf
    apply Finset.mem_map.mpr
    refine ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩

theorem card_zeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q) :
    (zeroOnColorings S q hq).card = q ^ (Fintype.card V - S.card) := by
  classical
  unfold zeroOnColorings
  rw [Finset.card_map]
  simpa using card_colorings_zeroOn_finset S q hq

/-- Colorings with no zero-colored point on `S`. -/
def nonzeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q) :
    Finset (V → Fin q) := by
  classical
  exact Finset.univ.filter fun f =>
    ∀ x ∈ S, f x ≠ (⟨0, hq⟩ : Fin q)

@[simp] theorem mem_nonzeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q)
    (f : V → Fin q) :
    f ∈ nonzeroOnColorings S q hq ↔
      ∀ x ∈ S, f x ≠ (⟨0, hq⟩ : Fin q) := by
  simp [nonzeroOnColorings]

/-- Separating the line coordinates from their complement gives the exact
number of colorings with no zero on the line. -/
def nonzeroOnEquiv (P : V → Prop) [DecidablePred P]
    (q : ℕ) (hq : 0 < q) :
    {f : V → Fin q // ∀ x, P x → f x ≠ (⟨0, hq⟩ : Fin q)} ≃
      (({x : V // P x} → {c : Fin q // c ≠ (⟨0, hq⟩ : Fin q)}) ×
        ({x : V // ¬ P x} → Fin q)) where
  toFun f :=
    (fun x => ⟨f.1 x.1, f.2 x.1 x.2⟩, fun x => f.1 x.1)
  invFun g :=
    ⟨fun x => if hx : P x then (g.1 ⟨x, hx⟩).1 else g.2 ⟨x, hx⟩, by
      intro x hx
      simpa [hx] using (g.1 ⟨x, hx⟩).property⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    by_cases hx : P x <;> simp [hx]
  right_inv g := by
    apply Prod.ext
    · funext x
      apply Subtype.ext
      simp [x.2]
    · funext x
      simp [x.2]

/-- A nonzero value in `Fin q` has exactly `q-1` choices. -/
theorem card_fin_nonzero (q : ℕ) (hq : 0 < q) :
    Fintype.card {c : Fin q // c ≠ (⟨0, hq⟩ : Fin q)} = q - 1 := by
  classical
  rw [Fintype.card_of_subtype (Finset.univ.erase (⟨0, hq⟩ : Fin q)) (by intro c; simp)]
  simp

/-- Exact count of colorings which avoid zero on a specified finite set. -/
theorem card_colorings_nonzeroOn_finset (S : Finset V) (q : ℕ) (hq : 0 < q) :
    Fintype.card {f : V → Fin q // ∀ x, x ∈ S → f x ≠ (⟨0, hq⟩ : Fin q)} =
      (q - 1) ^ S.card * q ^ (Fintype.card V - S.card) := by
  classical
  rw [Fintype.card_congr (nonzeroOnEquiv (fun x => x ∈ S) q hq)]
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, card_fin_nonzero]
  rw [Fintype.card_subtype_compl (fun x : V => x ∈ S)]
  rw [Fintype.card_of_subtype S (by intro x; simp)]
  simp only [Fintype.card_fin]

/-- The empty-intersection event has exactly the standard product count. -/
theorem card_nonzeroOnColorings (S : Finset V) (q : ℕ) (hq : 0 < q) :
    (nonzeroOnColorings S q hq).card =
      (q - 1) ^ S.card * q ^ (Fintype.card V - S.card) := by
  classical
  unfold nonzeroOnColorings
  let P : (V → Fin q) → Prop := fun f => ∀ x ∈ S, f x ≠ (⟨0, hq⟩ : Fin q)
  change (Finset.univ.filter P).card = _
  rw [← Fintype.card_of_subtype
    (p := P) (Finset.univ.filter P) (by intro f; simp [P])]
  simpa [P] using card_colorings_nonzeroOn_finset S q hq

/-- Colorings having at least `t` zero-colored points in `S`. -/
def manyZeroColorings (S : Finset V) (q t : ℕ) (hq : 0 < q) :
    Finset (V → Fin q) := by
  classical
  exact Finset.univ.filter fun f =>
    t ≤ (S.filter fun x => f x = (⟨0, hq⟩ : Fin q)).card

@[simp] theorem mem_manyZeroColorings (S : Finset V) (q t : ℕ) (hq : 0 < q)
    (f : V → Fin q) :
    f ∈ manyZeroColorings S q t hq ↔
      t ≤ (S.filter fun x => f x = (⟨0, hq⟩ : Fin q)).card := by
  simp [manyZeroColorings]

/-- The number of colorings with at least `t` zeroes on `S` is at most the
number of `t`-subsets times the number of colorings forcing those coordinates
zero.  This is the exact finite union bound; no independence approximation is
used. -/
theorem card_manyZeroColorings_le (S : Finset V) (q t : ℕ) (hq : 0 < q) :
    (manyZeroColorings S q t hq).card ≤
      (S.powersetCard t).card * q ^ (Fintype.card V - t) := by
  classical
  let J := {T : Finset V // T ∈ S.powersetCard t}
  let events : J → Finset (V → Fin q) := fun T => zeroOnColorings T.1 q hq
  have hcover : manyZeroColorings S q t hq ⊆ Finset.univ.biUnion events := by
    intro f hf
    have hf' := (mem_manyZeroColorings S q t hq f).mp hf
    obtain ⟨T, hT, hzero⟩ := exists_zero_subset_of_card_zeroSet S f t (⟨0, hq⟩ : Fin q) hf'
    apply Finset.mem_biUnion.mpr
    refine ⟨⟨T, hT⟩, Finset.mem_univ _, ?_⟩
    exact (mem_zeroOnColorings T q hq f).2 hzero
  calc
    (manyZeroColorings S q t hq).card ≤ (Finset.univ.biUnion events).card :=
      Finset.card_le_card hcover
    _ ≤ ∑ T : J, (events T).card := by
      simpa [events] using (Finset.card_biUnion_le (s := Finset.univ) (t := events))
    _ = ∑ T : J, q ^ (Fintype.card V - t) := by
      apply Finset.sum_congr rfl
      intro T hT
      dsimp [events]
      rw [card_zeroOnColorings]
      have hTc : T.1.card = t := (Finset.mem_powersetCard.mp T.2).2
      rw [hTc]
    _ = Fintype.card J * q ^ (Fintype.card V - t) := by simp
    _ = (S.powersetCard t).card * q ^ (Fintype.card V - t) := by
      congr 1
      change Fintype.card {T : Finset V // T ∈ S.powersetCard t} = _
      exact Fintype.card_of_subtype (S.powersetCard t) (by intro T; simp)

/-- Empty or overfull lines are the bad colorings for a line. -/
def badLineColorings (S : Finset V) (q : ℕ) (hq : 0 < q) :
    Finset (V → Fin q) :=
  nonzeroOnColorings S q hq ∪ manyZeroColorings S q 1001 hq

/-- A line of size `m` contributes at most the sum of the empty and heavy
intersection counts. -/
theorem card_badLineColorings_le (S : Finset V) (q : ℕ) (hq : 0 < q) :
    (badLineColorings S q hq).card ≤
      (q - 1) ^ S.card * q ^ (Fintype.card V - S.card) +
        (S.powersetCard 1001).card * q ^ (Fintype.card V - 1001) := by
  unfold badLineColorings
  calc
    _ ≤ (nonzeroOnColorings S q hq).card + (manyZeroColorings S q 1001 hq).card :=
      Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add
      (Nat.le_of_eq (card_nonzeroOnColorings S q hq))
      (card_manyZeroColorings_le S q 1001 hq)

/-- Sufficient finite certificate: if the union bound for empty lines and
lines with at least 1001 selected points is smaller than the number of
colorings, one coloring meets every line in 1..1000 selected points. -/
theorem exists_coloring_with_line_intersections {L : Type*} [Fintype L]
    (lines : L → Finset V) (m q : ℕ) (hq : 0 < q)
    (hm : ∀ i, (lines i).card = m)
    (hbudget : Fintype.card L *
      ((q - 1) ^ m * q ^ (Fintype.card V - m) +
        Nat.choose m 1001 * q ^ (Fintype.card V - 1001)) <
      q ^ Fintype.card V) :
    ∃ f : V → Fin q, ∀ i : L,
      1 ≤ ((lines i).filter fun x => f x = (⟨0, hq⟩ : Fin q)).card ∧
      ((lines i).filter fun x => f x = (⟨0, hq⟩ : Fin q)).card ≤ 1000 := by
  classical
  let bad : L → Finset (V → Fin q) := fun i => badLineColorings (lines i) q hq
  have hbad : ∀ i, (bad i).card ≤
      ((q - 1) ^ m * q ^ (Fintype.card V - m) +
        Nat.choose m 1001 * q ^ (Fintype.card V - 1001)) := by
    intro i
    dsimp [bad]
    calc
      (badLineColorings (lines i) q hq).card ≤
          (q - 1) ^ (lines i).card * q ^ (Fintype.card V - (lines i).card) +
            ((lines i).powersetCard 1001).card * q ^ (Fintype.card V - 1001) :=
        card_badLineColorings_le (lines i) q hq
      _ = (q - 1) ^ m * q ^ (Fintype.card V - m) +
            Nat.choose m 1001 * q ^ (Fintype.card V - 1001) := by
        rw [Finset.card_powersetCard, hm i]
  have htotal : Fintype.card L *
      ((q - 1) ^ m * q ^ (Fintype.card V - m) +
        Nat.choose m 1001 * q ^ (Fintype.card V - 1001)) <
      Fintype.card (V → Fin q) := by
    simpa [card_all_colorings] using hbudget
  obtain ⟨f, hf⟩ := exists_avoiding_bad_sets_of_uniform_bound bad _ hbad htotal
  refine ⟨f, fun i => ?_⟩
  have hnotBad : f ∉ bad i := hf i
  change f ∉ badLineColorings (lines i) q hq at hnotBad
  have hnotEmpty : f ∉ nonzeroOnColorings (lines i) q hq := by
    intro hf'
    exact hnotBad (Finset.mem_union.mpr (Or.inl hf'))
  have hnotMany : f ∉ manyZeroColorings (lines i) q 1001 hq := by
    intro hf'
    exact hnotBad (Finset.mem_union.mpr (Or.inr hf'))
  have hsome : ∃ x ∈ lines i, f x = (⟨0, hq⟩ : Fin q) := by
    by_contra hx
    push Not at hx
    exact hnotEmpty ((mem_nonzeroOnColorings (lines i) q hq f).2 hx)
  have hnonempty : ((lines i).filter fun x => f x = (⟨0, hq⟩ : Fin q)).Nonempty := by
    rcases hsome with ⟨x, hxS, hxf⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxf⟩⟩
  have hpos : 0 < ((lines i).filter fun x => f x = (⟨0, hq⟩ : Fin q)).card :=
    Finset.card_pos.mpr hnonempty
  have hnotlarge : ¬ 1001 ≤ ((lines i).filter fun x => f x = (⟨0, hq⟩ : Fin q)).card := by
    intro hlarge
    exact hnotMany ((mem_manyZeroColorings (lines i) q 1001 hq f).2 hlarge)
  constructor <;> omega

end Green68FiniteColoring
