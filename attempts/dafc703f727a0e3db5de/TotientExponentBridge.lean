import PrimeExponentReduction

/-! The divisibility and parity reductions in the source commentary on A051903. -/

namespace OeisA51903Bridge

/-- Extract the exponent divisibility from the two divisibility inputs in the
source argument. The hypothesis `he_le` handles truncated natural subtraction. -/
theorem prime_pow_pred_dvd_exponent_of_totient
    {n p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (he_le : e ≤ n)
    (hpow : p ^ e ∣ n) (hphi : n.totient ∣ n - e) :
    p ^ (e - 1) ∣ e := by
  have hepos : 0 < e := by omega
  let d := p ^ (e - 1)
  have hdphi : d ∣ (p ^ e).totient := by
    rw [Nat.totient_prime_pow hp hepos]
    exact ⟨p - 1, rfl⟩
  have hdphin : d ∣ n.totient :=
    dvd_trans hdphi (Nat.totient_dvd_of_dvd hpow)
  have hdn : d ∣ n := by
    have hE : e - 1 + 1 = e := Nat.sub_add_cancel hepos
    have hde : d ∣ p ^ e := by
      refine ⟨p, ?_⟩
      dsimp [d]
      calc
        p ^ e = p ^ ((e - 1) + 1) := congrArg (p ^ ·) hE.symm
        _ = p ^ (e - 1) * p := pow_succ _ _
    exact dvd_trans hde hpow
  have hdnsub : d ∣ n - e := dvd_trans hdphin hphi
  have hsub : n - (n - e) = e := by omega
  have hde : d ∣ n - (n - e) := Nat.dvd_sub hdn hdnsub
  rw [hsub] at hde
  exact hde

theorem prime_exponent_forced_two_of_totient
    {n p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) (he_le : e ≤ n)
    (hpow : p ^ e ∣ n) (hphi : n.totient ∣ n - e) :
    p = 2 ∧ e = 2 := by
  exact OeisA51903Sprint.prime_pow_pred_dvd_exponent hp he
    (prime_pow_pred_dvd_exponent_of_totient hp he he_le hpow hphi)

/-- Application to the maximum prime multiplicity, once the selected prime's
power divisibility in `n` has been established from factorization. -/
theorem max_exponent_prime_forced_two
    {n p : ℕ} (hn : 4 < n) (hp : p.Prime) (he : 2 ≤ OeisA51903.a n)
    (hcount : n.primeFactorsList.count p = OeisA51903.a n)
    (hpow : p ^ n.primeFactorsList.count p ∣ n)
    (hphi : n.totient ∣ n - OeisA51903.a n) :
    p = 2 ∧ OeisA51903.a n = 2 := by
  have hpow' : p ^ OeisA51903.a n ∣ n := by rwa [← hcount]
  have hle : OeisA51903.a n ≤ n := by
    have hpowlower : OeisA51903.a n ≤ p ^ OeisA51903.a n := by
      have hmul := Nat.mul_le_pow (by decide : 2 ≠ 1) (OeisA51903.a n)
      have hbase : 2 ^ OeisA51903.a n ≤ p ^ OeisA51903.a n :=
        Nat.pow_le_pow_left hp.two_le _
      omega
    exact hpowlower.trans (Nat.le_of_dvd (by omega) hpow')
  exact prime_exponent_forced_two_of_totient hp he hle hpow' hphi

/-- A useful terminal contradiction in the `e=2` branch: any factor of four in
both `n` and `φ(n)` would force it to divide `2`. -/
theorem four_dvd_totient_contradicts_div_four_sub_two
    {n : ℕ} (h4n : 4 ∣ n) (h4phi : 4 ∣ n.totient)
    (hphi : n.totient ∣ n - 2) (h2le : 2 ≤ n) : False := by
  have h4sub : 4 ∣ n - 2 := dvd_trans h4phi hphi
  obtain ⟨u, hu⟩ := h4n
  obtain ⟨v, hv⟩ := h4sub
  omega

/-- The direct `8 ∣ n` case of the source's `4 ∣ n`, `φ(n) ∣ n-2`
contradiction, using `φ(8)=4`. -/
theorem eight_dvd_contradiction
    {n : ℕ} (hn : 4 < n) (h8n : 8 ∣ n) (hphi : n.totient ∣ n - 2) : False := by
  have hphi8 : (8 : ℕ).totient = 4 := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have h4phi : 4 ∣ n.totient := by
    have h := Nat.totient_dvd_of_dvd h8n
    rw [← hphi8]
    exact h
  exact four_dvd_totient_contradicts_div_four_sub_two
    (dvd_trans (by norm_num : 4 ∣ 8) h8n) h4phi hphi (by omega)

/-- The odd cofactor branch: for `n=4m` with odd `m>1`, the totient is
divisible by four, which is incompatible with `φ(n) ∣ n-2`. -/
theorem four_mul_odd_cofactor_contradiction
    {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (hphi : (4 * m).totient ∣ 4 * m - 2) : False := by
  have hcop2 : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hodd
  have hcop4 : Nat.Coprime 4 m := by
    simpa [show 4 = 2 ^ 2 by norm_num] using hcop2.pow_left 2
  have hm3 : 2 < m := by
    by_contra h
    have : m = 2 := by omega
    subst m
    exact (Nat.not_even_iff_odd.2 hodd) ⟨1, by norm_num⟩
  obtain ⟨k, hk⟩ := (Nat.totient_even hm3)
  have hphi4 : (4 : ℕ).totient = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.totient_prime_pow Nat.prime_two (by norm_num)]
    norm_num
  have h4phi : 4 ∣ (4 * m).totient := by
    rw [Nat.totient_mul hcop4]
    rw [hphi4]
    rw [hk]
    exact ⟨k, by ring⟩
  have h4n : 4 ∣ 4 * m := ⟨m, rfl⟩
  exact four_dvd_totient_contradicts_div_four_sub_two h4n h4phi hphi (by omega)

/-- The elementary split used to select one of the preceding two
contradiction lemmas. -/
theorem four_dvd_split
    {n : ℕ} (hn : 4 < n) (h4n : 4 ∣ n) :
    (8 ∣ n) ∨ ∃ m, n = 4 * m ∧ 1 < m ∧ Odd m := by
  obtain ⟨m, rfl⟩ := h4n
  by_cases h8 : 8 ∣ 4 * m
  · exact Or.inl h8
  · right
    have hnotEven : ¬ Even m := by
      intro he
      obtain ⟨k, hk⟩ := Even.two_dvd he
      apply h8
      refine ⟨k, ?_⟩
      rw [hk]
      ring
    exact ⟨m, rfl, by omega, Nat.not_even_iff_odd.mp hnotEven⟩

end OeisA51903Bridge
