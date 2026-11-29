import Gacha.ThueGapCert

namespace MathGacha

/-- Endpoints and three rational approximants, ordered by increasing real root. -/
structure ThueGapBand where
  lo : ℤ
  hi : ℤ
  first : ℤ × ℤ
  second : ℤ × ℤ
  third : ℤ × ℤ

abbrev ThueReducedApprox (L U : ℤ) (r : ℤ × ℤ) : Prop :=
  U < r.2 ∧ 2*r.2 ≤ L^2 ∧ U*|thueCubic r.1 r.2| ≤ r.2^2 ∧ Int.gcd r.1 r.2 = 1

def thueGapBandCheck (c : ThueGapBand) : Bool :=
  decide (2 ≤ c.lo ∧
    ThueReducedApprox c.lo c.hi c.first ∧
    ThueReducedApprox c.lo c.hi c.second ∧
    ThueReducedApprox c.lo c.hi c.third ∧
    (-5*c.first.2 ≤ c.first.1 ∧ c.first.1 ≤ -4*c.first.2) ∧
    (c.second.2 ≤ c.second.1 ∧ c.second.1 ≤ 2*c.second.2) ∧
    (5*c.third.2 ≤ 2*c.third.1 ∧ c.third.1 ≤ 3*c.third.2))

theorem thueGapBand_excludes {c : ThueGapBand} (hc : thueGapBandCheck c = true)
    {b t : ℤ} (hlo : c.lo ≤ b) (hhi : b ≤ c.hi) : |thueCubic t b| ≠ 2 := by
  intro hroot
  obtain ⟨hl, h1,h2,h3,s1,s2,s3⟩ := of_decide_eq_true hc
  have hb : 2 ≤ b := hl.trans hlo
  have useApprox (r : ℤ × ℤ) (hr : ThueReducedApprox c.lo c.hi r)
      (hq : 3*(b*r.2)^2 ≤ |thueQuadraticGap t b r.1 r.2|) : False :=
    thueGap_singleApproximant_excluded (L := c.lo) (U := c.hi) (p := r.1) (q := r.2)
      (by omega) hlo hhi hr.1 (by omega) (by linarith only [hb,hhi,hr.1])
      hr.2.1 hroot hr.2.2.1 hr.2.2.2 hq
  rcases thueCubic_abs_two_intervals hb hroot with hs | hs | hs
  · exact useApprox c.first h1 (thueQuadraticGap_first (by omega)
      (by linarith only [hb,hhi,h1.1]) hs s1)
  · exact useApprox c.second h2 (thueQuadraticGap_second (by omega)
      (by linarith only [hb,hhi,h2.1]) hs s2)
  · exact useApprox c.third h3 (thueQuadraticGap_third (by omega)
      (by linarith only [hb,hhi,h3.1]) hs s3)

/-- The next interval starts one integer after the previous endpoint. -/
def thueGapBandsCover (L U : ℤ) : List ThueGapBand → Bool
  | [] => decide (U < L)
  | c :: cs => decide (c.lo = L ∧ c.lo ≤ c.hi) && thueGapBandsCover (c.hi+1) U cs

theorem thueGapBands_exclude {cs : List ThueGapBand} {L U b t : ℤ}
    (hc : thueGapBandsCover L U cs = true) (hcheck : cs.all thueGapBandCheck = true)
    (hb : L ≤ b) (hu : b ≤ U) : |thueCubic t b| ≠ 2 := by
  induction cs generalizing L with
  | nil =>
      have hlt : U < L := of_decide_eq_true hc
      omega
  | cons c cs ih =>
      change (decide (c.lo=L ∧ c.lo≤c.hi) && thueGapBandsCover (c.hi+1) U cs) = true at hc
      rcases Bool.and_eq_true_iff.mp hc with ⟨hstart,hrest⟩
      have he := of_decide_eq_true hstart
      have hvalid : thueGapBandCheck c = true ∧ cs.all thueGapBandCheck = true := by
        simpa only [List.all_cons, Bool.and_eq_true_iff] using hcheck
      by_cases hle : b ≤ c.hi
      · exact thueGapBand_excludes hvalid.1 (by omega) hle
      · exact ih hrest hvalid.2 (by omega)

end MathGacha
