import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace MathGacha

/-- Each denominator has two local obstructions, for right sides 2 and -2.
The stored integers are one less than the respective moduli. -/
def smallThueModuli : List (ℕ × ℕ) := [
    (12, 10), (10, 18), (10, 16), (12, 16), (12, 16), (6, 6), (16, 10), (10, 16), (16, 16), (16, 12),
    (16, 22), (12, 10), (6, 6), (10, 18), (18, 22), (18, 30), (12, 10), (12, 10), (10, 12), (6, 6),
    (30, 16), (18, 16), (16, 10), (10, 22), (10, 12), (16, 16), (6, 6), (16, 10), (16, 10), (10, 28),
    (12, 18), (52, 12), (22, 12), (6, 6), (10, 46), (10, 12), (18, 16), (12, 12), (22, 10), (12, 10),
    (6, 6), (18, 16), (12, 16), (12, 28), (16, 10), (10, 12), (10, 18), (6, 6), (22, 12), (22, 10),
    (12, 10), (10, 18), (12, 30), (18, 16), (6, 6), (12, 10), (10, 16), (10, 12), (28, 12), (16, 16),
    (16, 10), (6, 6), (10, 22), (12, 12), (18, 46), (12, 18), (28, 10), (10, 42), (6, 6), (12, 18),
    (36, 12), (18, 10), (18, 10), (10, 16), (16, 12), (6, 6), (12, 12), (16, 10), (10, 28), (10, 22),
    (18, 70), (12, 22), (6, 6), (18, 10), (10, 12), (58, 22), (42, 22), (28, 12), (22, 10), (6, 6),
    (10, 16), (12, 40), (28, 16), (16, 10), (12, 10), (10, 18), (6, 6), (18, 12), (18, 40)
  ]

def smallThueObstruction (b m : ℕ) (s : ℤ) : Bool :=
  decide (∀ x : ZMod (m+1),
    x^3-15*(b : ZMod (m+1))^2*x+20*(b : ZMod (m+1))^3 ≠ (s : ZMod (m+1)))

theorem smallThueModuli_valid :
    ∀ i : Fin 99,
      let row := smallThueModuli[i.val]?.getD (0,0)
      (smallThueObstruction (i.val+2) row.1 2 &&
        smallThueObstruction (i.val+2) row.2 (-2)) = true := by decide +kernel

theorem smallThueObstruction_excludes {b m : ℕ} {s t : ℤ}
    (hc : smallThueObstruction b m s = true) :
    t^3-15*(b:ℤ)^2*t+20*(b:ℤ)^3 ≠ s := by
  intro he
  have h := congrArg (fun n : ℤ => (n : ZMod (m+1))) he
  push_cast at h
  exact (of_decide_eq_true hc) (t : ZMod (m+1)) h

theorem thueSmallNoRoot {t b : ℤ} (hlo : 2 ≤ b) (hhi : b ≤ 100) :
    |t^3-15*b^2*t+20*b^3| ≠ 2 := by
  let i : Fin 99 := ⟨(b-2).toNat, by omega⟩
  have hi : (↑(i.val+2) : ℤ) = b := by dsimp [i]; omega
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (smallThueModuli_valid i)
  have hp := smallThueObstruction_excludes (t:=t) h1
  have hn := smallThueObstruction_excludes (t:=t) h2
  rw [hi] at hp hn
  intro habs
  rcases le_total 0 (t^3-15*b^2*t+20*b^3) with hs | hs
  · rw [abs_of_nonneg hs] at habs
    exact hp habs
  · rw [abs_of_nonpos hs] at habs
    exact hn (by omega)

/-- Only the solutions with b = ±1 need a separate norm check. -/
theorem thueSmallSquareNorm {a b : ℤ} {z : ℕ}
    (h : a^3+6*a^2*b-3*a*b^2-2*b^3=2)
    (hn : a^2+b^2=(z:ℤ)^2) (hb : |b| ≤ 1) : z = 1 := by
  obtain ⟨hbl, hbu⟩ := abs_le.mp hb
  interval_cases b
  · have hprod : a*(a^2-6*a-3)=0 := by linarith only [h]
    rcases mul_eq_zero.mp hprod with ha | hq
    · subst a
      norm_num at hn
      have hznonneg : (0:ℤ) ≤ z := by positivity
      have hzn : z ≠ 0 := by intro he; subst z; norm_num at hn
      have hzle : (z:ℤ) ≤ 1 := by nlinarith only [hn, sq_nonneg ((z:ℤ)-1)]
      omega
    · have hs : (a-3)^2=12 := by linarith only [hq]
      have hlo : -1 ≤ a := by nlinarith only [hq, sq_nonneg (a+1)]
      have hhi : a ≤ 7 := by nlinarith only [hq, sq_nonneg (a-7)]
      interval_cases a <;> norm_num at hs
  · have hd : a ∣ (2:ℤ) := ⟨a^2, by linarith only [h]⟩
    have hab := Int.le_of_dvd (by decide : (0:ℤ)<2) hd
    have hdn : -a ∣ (2:ℤ) := (neg_dvd.mpr hd)
    have hal := Int.le_of_dvd (by decide : (0:ℤ)<2) hdn
    have halo : -2 ≤ a := by omega
    interval_cases a <;> norm_num at h
  · have hd : a ∣ (4:ℤ) := ⟨a^2+6*a-3, by linarith only [h]⟩
    have hab := Int.le_of_dvd (by decide : (0:ℤ)<4) hd
    have hal := Int.le_of_dvd (by decide : (0:ℤ)<4) (neg_dvd.mpr hd)
    have halo : -4 ≤ a := by omega
    interval_cases a <;> norm_num at h
    norm_num at hn
    have hznonneg : (0:ℤ) ≤ z := by positivity
    have hzlo : (2:ℤ) ≤ z := by
      by_contra! hsmall
      have hcases : z=0 ∨ z=1 := by omega
      rcases hcases with rfl | rfl <;> norm_num at hn
    nlinarith only [hn, hzlo, sq_nonneg ((z:ℤ)-2)]

end MathGacha
