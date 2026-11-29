import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

open Nat

namespace MathGacha

/-- The prime factors above `n` are retained explicitly in the binomial estimate. -/
theorem centralBinom_le_dyadicPrimeProduct {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤
      (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
  have hnpos : 0 < n := by omega
  have h2npos : 1 ≤ 2 * n := by omega
  let S := (Finset.range (2 * n + 1)).filter Nat.Prime
  let f (p : ℕ) := p ^ (n.centralBinom).factorization p
  let L := S.filter (fun p => p ≤ Nat.sqrt (2 * n))
  let B := S.filter (fun p => Nat.sqrt (2 * n) < p)
  let M := B.filter (fun p => p ≤ 2 * n / 3)
  let R := B.filter (fun p => 2 * n / 3 < p)
  let J := R.filter (fun p => n < p)
  let K := R.filter (fun p => p ≤ n)
  have hprimeProd : (∏ p ∈ S, f p) = n.centralBinom := by
    have hfilter : (∏ p ∈ S, f p) = ∏ p ∈ Finset.range (2 * n + 1), f p := by
      refine Finset.prod_filter_of_ne fun p hp hnot => ?_
      contrapose hnot
      dsimp only [f]
      rw [factorization_eq_zero_of_not_prime n.centralBinom hnot, pow_zero]
    exact hfilter.trans n.prod_pow_factorization_centralBinom
  have hsplit : (∏ p ∈ S, f p) =
      (∏ p ∈ L, f p) * (∏ p ∈ M, f p) * (∏ p ∈ K, f p) * (∏ p ∈ J, f p) := by
    have h1 : (∏ p ∈ L, f p)*(∏ p ∈ B, f p) = ∏ p ∈ S, f p := by
      simpa only [L,B,not_le] using
        Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ Nat.sqrt (2*n)) f
    have h2 : (∏ p ∈ M, f p)*(∏ p ∈ R, f p) = ∏ p ∈ B, f p := by
      simpa only [M,R,not_le] using
        Finset.prod_filter_mul_prod_filter_not B (fun p => p ≤ 2*n/3) f
    have h3 : (∏ p ∈ J, f p)*(∏ p ∈ K, f p) = ∏ p ∈ R, f p := by
      simpa only [J,K,not_lt] using
        Finset.prod_filter_mul_prod_filter_not R (fun p => n < p) f
    rw [← h1,← h2,← h3]
    ring
  have hlow : (∏ p ∈ L, f p) ≤ (2 * n) ^ Nat.sqrt (2 * n) := by
    dsimp [L, f]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ 2*n)).trans ?_
    · exact pow_factorization_choose_le (mul_pos two_pos hnpos)
    · have hcard : (Finset.Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ h2npos ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨hS, hsmall⟩ := Finset.mem_filter.mp hp
      obtain ⟨_, hpprime⟩ := Finset.mem_filter.mp hS
      exact Finset.mem_Icc.mpr ⟨hpprime.one_lt.le, hsmall⟩
  have hmid : (∏ p ∈ M, f p) ≤ 4 ^ (2 * n / 3) := by
    dsimp [M, B, f]
    calc
      (∏ p ∈ (S.filter (fun p => Nat.sqrt (2 * n) < p)).filter (fun p => p ≤ 2 * n / 3), f p) ≤
          ∏ p ∈ (S.filter (fun p => Nat.sqrt (2 * n) < p)).filter (fun p => p ≤ 2 * n / 3), p := by
        refine Finset.prod_le_prod' fun p hp => ?_
        obtain ⟨hB, hcap⟩ := Finset.mem_filter.mp hp
        obtain ⟨hS, hlarge⟩ := Finset.mem_filter.mp hB
        have hpprime := (Finset.mem_filter.mp hS).2
        have hfac : (n.centralBinom).factorization p ≤ 1 :=
          Nat.factorization_choose_le_one (sqrt_lt'.mp hlarge)
        exact (pow_right_mono₀ hpprime.one_lt.le hfac).trans (pow_one p).le
      _ ≤ primorial (2 * n / 3) := by
        unfold primorial
        apply Finset.prod_le_prod_of_subset_of_one_le'
        · intro p hp
          obtain ⟨hB, hcap⟩ := Finset.mem_filter.mp hp
          obtain ⟨hS, _⟩ := Finset.mem_filter.mp hB
          obtain ⟨_, hpprime⟩ := Finset.mem_filter.mp hS
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpprime⟩
        · intro p hp _
          exact (Finset.mem_filter.mp hp).2.one_lt.le
      _ ≤ 4 ^ (2 * n / 3) := primorial_le_four_pow _
  have hzero : (∏ p ∈ K, f p) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpR, hple⟩
    rcases Finset.mem_filter.mp hpR with ⟨_, hgt⟩
    have hp_le_n : p ≤ n := hple
    have hlarge : 2 * n < 3 * p := by omega
    change p ^ (n.centralBinom).factorization p = 1
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hp_le_n hlarge,
      pow_zero]
  have hhigh : (∏ p ∈ J, f p) ≤
      (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
    dsimp [J, R, B, f]
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ 2*n)).trans ?_
    · rcases Finset.mem_filter.mp hp with ⟨hpR, hlarge⟩
      rcases Finset.mem_filter.mp hpR with ⟨hpB, _⟩
      rcases Finset.mem_filter.mp hpB with ⟨hpS, hpbig⟩
      rcases Finset.mem_filter.mp hpS with ⟨hp_range, hpprime⟩
      have hp_range' := Finset.mem_range.mp hp_range
      have hp2 : p ≤ 2 * n := by omega
      have hfac : (n.centralBinom).factorization p ≤ 1 :=
        Nat.factorization_choose_le_one (sqrt_lt'.mp hpbig)
      calc
        p ^ (n.centralBinom).factorization p ≤ p :=
          (pow_right_mono₀ hpprime.one_lt.le hfac).trans (pow_one p).le
        _ ≤ 2 * n := hp2
    · have hJsub : J ⊆ (Finset.Ioc n (2 * n)).filter Nat.Prime := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpR, hlarge⟩
        rcases Finset.mem_filter.mp hpR with ⟨hpB, _⟩
        rcases Finset.mem_filter.mp hpB with ⟨hpS, _⟩
        rcases Finset.mem_filter.mp hpS with ⟨hprange, hpprime⟩
        have hp2 : p ≤ 2 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hprange)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hlarge, hp2⟩, hpprime⟩
      rw [Finset.prod_const]
      exact pow_right_mono₀ h2npos (Finset.card_le_card hJsub)
  calc
    n.centralBinom = (∏ p ∈ L, f p) * (∏ p ∈ M, f p) *
        (∏ p ∈ K, f p) * (∏ p ∈ J, f p) := hprimeProd.symm.trans hsplit
    _ ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * 1 *
        (2 * n) ^ ((Finset.Ioc n (2 * n)).filter Nat.Prime).card := by
      rw [hzero]
      gcongr
    _ = _ := by ring

end MathGacha
