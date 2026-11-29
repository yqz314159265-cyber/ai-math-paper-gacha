import AperyFamilies
import Mathlib.Data.Set.Finite.Range

namespace AperyFamilies

/-- The proven indices already form an unbounded subset of the natural numbers. -/
theorem irreducible_indices_unbounded (M : ℕ) :
    ∃ n ≥ M, Irreducible (OeisA5258.aperyPoly n) := by
  refine ⟨2 ^ M, ?_, aperyPoly_irreducible_twoPow M⟩
  induction M with
  | zero => simp
  | succ M ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ M := by positivity
      omega

theorem infinitely_many_irreducible_indices :
    {n : ℕ | Irreducible (OeisA5258.aperyPoly n)}.Infinite := by
  intro hf
  obtain ⟨C, hC⟩ := hf.bddAbove
  obtain ⟨n, hn, hirr⟩ := irreducible_indices_unbounded (C + 1)
  have hle : n ≤ C := hC hirr
  omega

end AperyFamilies
