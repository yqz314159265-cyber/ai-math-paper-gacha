import Mathlib.Tactic

namespace MathGacha

/-- The two possible residues of the signed factor parametrization force one
of the two cubic discriminants to be a square. -/
theorem traceCubicDiscriminant {N G c a b : ℕ} (hG : 3≤G)
    (ha : 0<a) (hb : 0<b) (haG : a<G) (hbG : b<G)
    (hc : N+1=G*c) (hN : N=(G*a+1)*(G*b-1)) :
    (∃ s : ℕ, (c%G)^2+4*(c/G)=s^2) ∨
      (∃ s : ℕ, (G-c%G)^2+4*(c/G+1)=s^2) := by
  have hGb : G*b-1+1=G*b := Nat.sub_add_cancel (by nlinarith [hG,hb])
  have htmp : G*c=(G*a+1)*(G*b-1)+1 := by rw [← hc,hN]
  have hlinear : c+a=G*(a*b)+b := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<G by omega)
    have hm := congrArg (fun z => (G*a)*z) hGb
    nlinarith only [htmp,hm,hGb]
  by_cases hba : a≤b
  · have hdiff : a+(b-a)=b := Nat.add_sub_of_le hba
    have hform : c=(b-a)+G*(a*b) := by omega
    have hr : b-a<G := by omega
    have hmod : c%G=b-a := by rw [hform,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    have hdiv : c/G=a*b := by
      rw [hform,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hr,Nat.zero_add]
    refine Or.inl ⟨a+b,?_⟩
    rw [hmod,hdiv]
    have eqn (u d : ℕ) : d^2+4*(u*(u+d))=(u+(u+d))^2 := by ring
    simpa only [hdiff] using eqn a (b-a)
  · have hdiff : b+(a-b)=a := Nat.add_sub_of_le (by omega)
    have habsub : a*b-1+1=a*b := Nat.sub_add_cancel (Nat.mul_pos ha hb)
    have hGprod : G*(a*b-1)+G=G*(a*b) := by
      calc
        _ = G*((a*b-1)+1) := by rw [Nat.mul_add,Nat.mul_one]
        _ = _ := congrArg (fun x => G*x) habsub
    have hrem : a-b<G := by omega
    have hr : G-(a-b)<G := by omega
    have hform : c=(G-(a-b))+G*(a*b-1) := by omega
    have hmod : c%G=G-(a-b) := by rw [hform,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
    have hdiv : c/G=a*b-1 := by
      rw [hform,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hr,Nat.zero_add]
    refine Or.inr ⟨a+b,?_⟩
    rw [hmod,hdiv,habsub,show G-(G-(a-b))=a-b by omega]
    have eqn (u d : ℕ) : d^2+4*((u+d)*u)=(u+d+u)^2 := by ring
    simpa only [hdiff] using eqn b (a-b)

end MathGacha
