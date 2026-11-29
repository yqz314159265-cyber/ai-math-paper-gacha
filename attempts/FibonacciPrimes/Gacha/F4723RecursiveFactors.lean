import Gacha.F4723LucasNodes
import Gacha.F4723OrderUnits

namespace MathGacha

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem f4723CofactorDivision : f4723Cofactor%f4723Order=f4723Remainder ∧
    f4723Cofactor/f4723Order=f4723Quotient := by
  have hs : f4723Remainder<f4723Order := by decide +kernel
  have heq : f4723Cofactor=f4723Remainder+f4723Order*f4723Quotient := by decide +kernel
  constructor
  · rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · rw [heq, Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_eq_of_lt hs, Nat.zero_add]

theorem f4723OrderCertificate : largeOrderCertificate f4723Modulus f4723Order := by
  have hq : f4723OrderFactors.Forall Nat.Prime := List.forall_iff_forall_mem.mpr f4723OrderFactorsPrime
  apply largeOrderOfResidueTests (w:=f4723Witness) (f:=f4723Fuel) (by decide +kernel) f4723OrderFactors
    (by decide +kernel) hq f4723ResiduePower
  exact ⟨f4723Unit00, f4723Unit01, f4723Unit02, f4723Unit03, f4723Unit04, f4723Unit05, f4723Unit06, f4723Unit07, f4723Unit08, f4723Unit09, f4723Unit10, f4723Unit11, f4723Unit12, f4723Unit13, f4723Unit14, f4723Unit15, f4723Unit16⟩

theorem f4723DiscriminantCheck : (f4723Cofactor%f4723Order)^2 < 4*(f4723Cofactor/f4723Order) ∨
    (Nat.sqrt ((f4723Cofactor%f4723Order)^2-4*(f4723Cofactor/f4723Order)))^2 ≠
      (f4723Cofactor%f4723Order)^2-4*(f4723Cofactor/f4723Order) := by
  rcases f4723CofactorDivision with ⟨hrem,hquo⟩
  rw [hrem,hquo]
  right
  have hmod : (f4723Remainder^2-4*f4723Quotient)%8=5 := by decide +kernel
  intro heq
  rw [← heq] at hmod
  let m := Nat.sqrt (f4723Remainder^2-4*f4723Quotient)
  have hn : ∀ j : Fin 8, j.val^2%8≠5 := by decide +kernel
  apply hn ⟨m%8,Nat.mod_lt _ (by decide)⟩
  exact (Nat.pow_mod m 2 8).symm.trans hmod

theorem f4723PrimeR : Nat.Prime f4723Modulus := by
  exact primeOfCubicOrderSqrt (N:=f4723Modulus) (d:=f4723Order) (c:=f4723Cofactor)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    f4723OrderCertificate f4723DiscriminantCheck

end MathGacha
