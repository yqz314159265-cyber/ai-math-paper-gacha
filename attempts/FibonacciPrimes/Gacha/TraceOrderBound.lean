import Gacha.TraceRoots
import Mathlib.GroupTheory.OrderOfElement

namespace MathGacha

/-- A nonzero element with a prescribed inverse trace over `F_q` has order at most `q+1`.
Frobenius sends it either to itself or to its inverse, giving the sharper bounds `q-1`
and `q+1`, respectively. -/
theorem traceOrderBranches {q : ℕ} [Fact q.Prime] (t : ZMod q) :
    ∃ u : AlgebraicClosure (ZMod q), u ≠ 0 ∧
      u + u⁻¹ = algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) t ∧
        (orderOf u ∣ q - 1 ∨ orderOf u ∣ q + 1) := by
  let E := AlgebraicClosure (ZMod q)
  let f : ZMod q →+* E := algebraMap (ZMod q) E
  obtain ⟨u, hu0, htrace⟩ := exists_unit_with_trace (f t)
  have htraceFrob : u ^ q + (u ^ q)⁻¹ = u + u⁻¹ := by
    calc
      u ^ q + (u ^ q)⁻¹ = (u + u⁻¹) ^ q := by rw [add_pow_char, inv_pow]
      _ = f t := by rw [htrace, ← map_pow, ZMod.pow_card]
      _ = u + u⁻¹ := htrace.symm
  have hbranch : u ^ q = u ∨ u ^ q = u⁻¹ :=
    (inverseTrace_eq_iff_eq_or_inv (pow_ne_zero q hu0) hu0).mp htraceFrob
  refine ⟨u, hu0, htrace, ?_⟩
  rcases hbranch with hq | hq
  · have hpow' : u ^ (q - 1 + 1) = u ^ (q - 1) * u := pow_succ u (q - 1)
    rw [Nat.sub_add_cancel (Fact.out : q.Prime).one_le] at hpow'
    have hmul : u ^ (q - 1) * u = 1 * u := by simpa using hpow'.symm.trans hq
    have hpow : u ^ (q - 1) = 1 := mul_right_cancel₀ hu0 hmul
    exact Or.inl (orderOf_dvd_of_pow_eq_one hpow)
  · have hpow : u ^ (q + 1) = 1 := by
      rw [pow_succ, hq]
      exact inv_mul_cancel₀ hu0
    exact Or.inr (orderOf_dvd_of_pow_eq_one hpow)

/-- The order of a nonzero element with a prescribed inverse trace over `F_q` is at most `q+1`. -/
theorem traceOrderBound {q : ℕ} [Fact q.Prime] (t : ZMod q) :
    ∃ u : AlgebraicClosure (ZMod q), u ≠ 0 ∧
      u + u⁻¹ = algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) t ∧ orderOf u ≤ q + 1 := by
  obtain ⟨u, hu, htrace, hbranch⟩ := traceOrderBranches t
  refine ⟨u, hu, htrace, ?_⟩
  rcases hbranch with hdiv | hdiv
  · exact le_trans
      (Nat.le_of_dvd (Nat.sub_pos_of_lt (Fact.out : q.Prime).one_lt) hdiv) (by omega)
  · exact Nat.le_of_dvd (by omega) hdiv

end MathGacha
