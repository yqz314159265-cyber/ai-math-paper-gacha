import TotientExponentBridge

/-! The elementary equivalence described in the pinned A051903 source commentary. -/

namespace OeisA51903Bridge

/-- The proposition of the pinned Lehmer totient question. -/
def LehmerQuestion : Prop :=
  ∃ n > 1, ¬Prime n ∧ Nat.totient n ∣ n - 1

theorem a_pos_of_one_lt {n : ℕ} (hn : 1 < n) : 0 < OeisA51903.a n := by
  have hlist : n.primeFactorsList ≠ [] := (Nat.primeFactorsList_ne_nil n).2 hn
  have hcounts : (n.primeFactorsList.map (n.primeFactorsList.count ·)) ≠ [] := by
    simp [hlist]
  have hmem := OeisA51903Sprint.foldr_max_mem_of_ne_nil _ hcounts
  obtain ⟨p, hp, hcount⟩ := List.mem_map.mp hmem
  have hpos : 0 < n.primeFactorsList.count p := (List.count_pos_iff).2 hp
  change n.primeFactorsList.count p = OeisA51903.a n at hcount
  exact hcount ▸ hpos

theorem squarefree_of_totient_dvd_sub_one
    {n : ℕ} (hn : 1 < n) (hdiv : n.totient ∣ n - 1) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpp
  have hp2 : p * p = p ^ 2 := by ring
  have hphiPow : p ∣ (p * p).totient := by
    rw [hp2, Nat.totient_prime_pow hp (by norm_num : 0 < 2)]
    exact ⟨p - 1, by simp⟩
  have hphiN : p ∣ n.totient :=
    dvd_trans hphiPow (Nat.totient_dvd_of_dvd hpp)
  have hpN : p ∣ n := by
    apply dvd_trans ?_ hpp
    exact ⟨p, by ring⟩
  have hpSub : p ∣ n - 1 := dvd_trans hphiN hdiv
  have hdiff : n - (n - 1) = 1 := by omega
  have hpOne : p ∣ 1 := hdiff ▸ Nat.dvd_sub hpN hpSub
  exact hp.ne_one (Nat.dvd_one.mp hpOne)

theorem a_eq_one_of_squarefree
    {n : ℕ} (hn : 1 < n) (hsf : Squarefree n) :
    OeisA51903.a n = 1 := by
  obtain ⟨p, _, hcount⟩ := OeisA51903Sprint.maxExponent_is_prime_factor_count hn
  have hnodup : n.primeFactorsList.Nodup :=
    (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsf
  have hcount_le := (List.nodup_iff_count_le_one.mp hnodup) p
  have hapos := a_pos_of_one_lt hn
  omega

theorem a_eq_one_of_lehmer_divisibility
    {n : ℕ} (hn : 1 < n) (hdiv : n.totient ∣ n - 1) :
    OeisA51903.a n = 1 :=
  a_eq_one_of_squarefree hn (squarefree_of_totient_dvd_sub_one hn hdiv)

/-- For `n>4`, the A051903 divisibility condition reduces to Lehmer's
totient divisibility condition. -/
theorem target_dvd_iff_lehmer_dvd
    {n : ℕ} (hn : 4 < n) :
    n.totient ∣ n - OeisA51903.a n ↔ n.totient ∣ n - 1 := by
  constructor
  · intro htarget
    have haPos := a_pos_of_one_lt (by omega : 1 < n)
    by_cases he : 2 ≤ OeisA51903.a n
    · obtain ⟨p, hp, hcount⟩ :=
        OeisA51903Sprint.maxExponent_is_prime_factor_count (by omega : 1 < n)
      have hn0 : n ≠ 0 := by omega
      have hpow : p ^ n.primeFactorsList.count p ∣ n := by
        apply (hp.pow_dvd_iff_le_factorization hn0).2
        rw [← Nat.primeFactorsList_count_eq]
      have hforced := max_exponent_prime_forced_two hn hp he hcount hpow htarget
      have h4n : 4 ∣ n := by
        have hpow' : p ^ OeisA51903.a n ∣ n := by simpa [hcount] using hpow
        rw [hforced.1, hforced.2] at hpow'
        norm_num at hpow'
        exact hpow'
      have hsub : n.totient ∣ n - 2 := hforced.2 ▸ htarget
      rcases four_dvd_split hn h4n with h8 | ⟨m, rfl, hm, hodd⟩
      · exact (eight_dvd_contradiction hn h8 hsub).elim
      · exact (four_mul_odd_cofactor_contradiction hm hodd hsub).elim
    · have ha : OeisA51903.a n = 1 := by omega
      simpa [ha] using htarget
  · intro hlehmer
    have ha := a_eq_one_of_lehmer_divisibility (by omega : 1 < n) hlehmer
    simpa [ha] using hlehmer

theorem lehmer_index_gt_four
    {n : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hdiv : n.totient ∣ n - 1) : 4 < n := by
  by_contra h
  have hnle : n ≤ 4 := by omega
  interval_cases n <;> contradiction

/-- The upstream A051903 existence question is equivalent to the formalized
Lehmer totient existence statement. This equivalence does not settle either. -/
theorem a051903_exists_iff_lehmer_exists :
    OeisA51903.Original ↔ LehmerQuestion := by
  constructor
  · rintro ⟨n, hn, hcomp, htarget⟩
    exact ⟨n, by omega, fun h => hcomp (Nat.prime_iff.mpr h), (target_dvd_iff_lehmer_dvd hn).mp htarget⟩
  · rintro ⟨n, hn, hcomp, hlehmer⟩
    have hnp : ¬ n.Prime := fun h => hcomp (Nat.prime_iff.mp h)
    have hn4 := lehmer_index_gt_four hn hnp hlehmer
    exact ⟨n, hn4, hnp, (target_dvd_iff_lehmer_dvd hn4).mpr hlehmer⟩

end OeisA51903Bridge
