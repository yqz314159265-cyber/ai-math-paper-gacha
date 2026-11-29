import Gacha.Negative2970
import Gacha.CompositePowerEven
import Gacha.CompositePowerOdd
import Gacha.PrimePowerMultiplier
import Gacha.PrimePowerPrefix.RowsBase
import Gacha.PrimePowerPrefix.Rows00
import Gacha.PrimePowerPrefix.Rows01
import Gacha.PrimePowerPrefix.Rows02
import Gacha.PrimePowerPrefix.Rows03
import Gacha.PrimePowerPrefix.Rows04
import Gacha.PrimePowerPrefix.Rows05
import Gacha.PrimePowerPrefix.Rows06
import Gacha.PrimePowerPrefix.Rows07
import Gacha.PrimePowerPrefix.Rows08
import Gacha.PrimePowerPrefix.Rows09
import Gacha.PrimePowerPrefix.Rows10
import Gacha.PrimePowerPrefix.Rows11
import Gacha.PrimePowerPrefix.Rows12
import Mathlib.Data.Nat.Prime.Factorial

namespace MathGacha

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The rows in the bounded prime-power exclusion certificate. -/
def primePowerPrefixRows : List PrimePowerPrefixRow :=
  primePowerPrefixRows00 ++ primePowerPrefixRows01 ++ primePowerPrefixRows02 ++ primePowerPrefixRows03 ++ primePowerPrefixRows04 ++ primePowerPrefixRows05 ++ primePowerPrefixRows06 ++ primePowerPrefixRows07 ++ primePowerPrefixRows08 ++ primePowerPrefixRows09 ++ primePowerPrefixRows10 ++ primePowerPrefixRows11 ++ primePowerPrefixRows12

def primePowerPrefixIndex : PrimePowerPrefixRow → ℕ
  | .unit p => p
  | .divisor p _ => p
  | .fermat p _ _ => p

def primePowerBadPrimeIndices : List ℕ :=
  [ 2, 19, 31, 37, 41, 53, 59, 61, 67, 71, 73, 79, 89, 97, 101, 103, 107, 109, 113, 127, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 439, 443, 457, 461, 463, 467, 479, 487, 491, 499, 503, 521, 523, 541, 547, 557, 563, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969 ]

theorem primePowerPrefixRows_check :
    primePowerPrefixRows.all primePowerPrefixRowCheck = true := by
  simp [primePowerPrefixRows, List.all_append, primePowerPrefixRows00_check ,primePowerPrefixRows01_check ,primePowerPrefixRows02_check ,primePowerPrefixRows03_check ,primePowerPrefixRows04_check ,primePowerPrefixRows05_check ,primePowerPrefixRows06_check ,primePowerPrefixRows07_check ,primePowerPrefixRows08_check ,primePowerPrefixRows09_check ,primePowerPrefixRows10_check ,primePowerPrefixRows11_check ,primePowerPrefixRows12_check]

theorem primePowerPrefixRows_indices :
    primePowerPrefixRows.map primePowerPrefixIndex = primePowerBadPrimeIndices := by decide +kernel

theorem primePowerPrefixSmallCoverage {p : ℕ} (hp : p.Prime) (hple : p ≤ 54) :
    p ∈ primePowerBadPrimeIndices ∨ p ∈ fibPrimeIndicesThrough2971 := by
  have small : ∀ j : Fin 55, j.val.Prime →
      j.val ∈ primePowerBadPrimeIndices ∨ j.val ∈ fibPrimeIndicesThrough2971 := by
    decide +kernel
  exact small ⟨p, by omega⟩ hp

theorem primePowerPrefixCoverage00 :
    ∀ j : Fin 128, ( 55 + j.val).Coprime (Nat.factorial 54) →
      55 + j.val ∈ primePowerBadPrimeIndices ∨
        55 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage01 :
    ∀ j : Fin 128, ( 183 + j.val).Coprime (Nat.factorial 54) →
      183 + j.val ∈ primePowerBadPrimeIndices ∨
        183 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage02 :
    ∀ j : Fin 128, ( 311 + j.val).Coprime (Nat.factorial 54) →
      311 + j.val ∈ primePowerBadPrimeIndices ∨
        311 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage03 :
    ∀ j : Fin 128, ( 439 + j.val).Coprime (Nat.factorial 54) →
      439 + j.val ∈ primePowerBadPrimeIndices ∨
        439 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage04 :
    ∀ j : Fin 128, ( 567 + j.val).Coprime (Nat.factorial 54) →
      567 + j.val ∈ primePowerBadPrimeIndices ∨
        567 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage05 :
    ∀ j : Fin 128, ( 695 + j.val).Coprime (Nat.factorial 54) →
      695 + j.val ∈ primePowerBadPrimeIndices ∨
        695 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage06 :
    ∀ j : Fin 128, ( 823 + j.val).Coprime (Nat.factorial 54) →
      823 + j.val ∈ primePowerBadPrimeIndices ∨
        823 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage07 :
    ∀ j : Fin 128, ( 951 + j.val).Coprime (Nat.factorial 54) →
      951 + j.val ∈ primePowerBadPrimeIndices ∨
        951 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage08 :
    ∀ j : Fin 128, ( 1079 + j.val).Coprime (Nat.factorial 54) →
      1079 + j.val ∈ primePowerBadPrimeIndices ∨
        1079 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage09 :
    ∀ j : Fin 128, ( 1207 + j.val).Coprime (Nat.factorial 54) →
      1207 + j.val ∈ primePowerBadPrimeIndices ∨
        1207 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage10 :
    ∀ j : Fin 128, ( 1335 + j.val).Coprime (Nat.factorial 54) →
      1335 + j.val ∈ primePowerBadPrimeIndices ∨
        1335 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage11 :
    ∀ j : Fin 128, ( 1463 + j.val).Coprime (Nat.factorial 54) →
      1463 + j.val ∈ primePowerBadPrimeIndices ∨
        1463 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage12 :
    ∀ j : Fin 128, ( 1591 + j.val).Coprime (Nat.factorial 54) →
      1591 + j.val ∈ primePowerBadPrimeIndices ∨
        1591 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage13 :
    ∀ j : Fin 128, ( 1719 + j.val).Coprime (Nat.factorial 54) →
      1719 + j.val ∈ primePowerBadPrimeIndices ∨
        1719 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage14 :
    ∀ j : Fin 128, ( 1847 + j.val).Coprime (Nat.factorial 54) →
      1847 + j.val ∈ primePowerBadPrimeIndices ∨
        1847 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage15 :
    ∀ j : Fin 128, ( 1975 + j.val).Coprime (Nat.factorial 54) →
      1975 + j.val ∈ primePowerBadPrimeIndices ∨
        1975 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage16 :
    ∀ j : Fin 128, ( 2103 + j.val).Coprime (Nat.factorial 54) →
      2103 + j.val ∈ primePowerBadPrimeIndices ∨
        2103 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage17 :
    ∀ j : Fin 128, ( 2231 + j.val).Coprime (Nat.factorial 54) →
      2231 + j.val ∈ primePowerBadPrimeIndices ∨
        2231 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage18 :
    ∀ j : Fin 128, ( 2359 + j.val).Coprime (Nat.factorial 54) →
      2359 + j.val ∈ primePowerBadPrimeIndices ∨
        2359 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage19 :
    ∀ j : Fin 128, ( 2487 + j.val).Coprime (Nat.factorial 54) →
      2487 + j.val ∈ primePowerBadPrimeIndices ∨
        2487 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage20 :
    ∀ j : Fin 128, ( 2615 + j.val).Coprime (Nat.factorial 54) →
      2615 + j.val ∈ primePowerBadPrimeIndices ∨
        2615 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage21 :
    ∀ j : Fin 128, ( 2743 + j.val).Coprime (Nat.factorial 54) →
      2743 + j.val ∈ primePowerBadPrimeIndices ∨
        2743 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel

theorem primePowerPrefixCoverage22 :
    ∀ j : Fin 101, ( 2871 + j.val).Coprime (Nat.factorial 54) →
      2871 + j.val ∈ primePowerBadPrimeIndices ∨
        2871 + j.val ∈ fibPrimeIndicesThrough2971 := by decide +kernel
theorem primePowerPrefixRows_complete {p : ℕ} (hp : p.Prime) (hple : p ≤ 2971)
    (hnot : p ∉ fibPrimeIndicesThrough2971) :
    p ∈ primePowerBadPrimeIndices := by
  by_cases hsmall : p ≤ 54
  · have hcover := primePowerPrefixSmallCoverage hp hsmall
    exact hcover.resolve_right hnot
  · have hcop : p.Coprime (Nat.factorial 54) := hp.coprime_factorial_of_lt (by omega)
    have hsegments : (55 ≤ p ∧ p ≤ 182) ∨
      (183 ≤ p ∧ p ≤ 310) ∨
      (311 ≤ p ∧ p ≤ 438) ∨
      (439 ≤ p ∧ p ≤ 566) ∨
      (567 ≤ p ∧ p ≤ 694) ∨
      (695 ≤ p ∧ p ≤ 822) ∨
      (823 ≤ p ∧ p ≤ 950) ∨
      (951 ≤ p ∧ p ≤ 1078) ∨
      (1079 ≤ p ∧ p ≤ 1206) ∨
      (1207 ≤ p ∧ p ≤ 1334) ∨
      (1335 ≤ p ∧ p ≤ 1462) ∨
      (1463 ≤ p ∧ p ≤ 1590) ∨
      (1591 ≤ p ∧ p ≤ 1718) ∨
      (1719 ≤ p ∧ p ≤ 1846) ∨
      (1847 ≤ p ∧ p ≤ 1974) ∨
      (1975 ≤ p ∧ p ≤ 2102) ∨
      (2103 ≤ p ∧ p ≤ 2230) ∨
      (2231 ≤ p ∧ p ≤ 2358) ∨
      (2359 ≤ p ∧ p ≤ 2486) ∨
      (2487 ≤ p ∧ p ≤ 2614) ∨
      (2615 ≤ p ∧ p ≤ 2742) ∨
      (2743 ≤ p ∧ p ≤ 2870) ∨
      (2871 ≤ p ∧ p ≤ 2971) := by omega
    rcases hsegments with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · let hj : Fin 128 := ⟨p - 55, by omega⟩
      have heq : 55 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (55 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage00 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 183, by omega⟩
      have heq : 183 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (183 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage01 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 311, by omega⟩
      have heq : 311 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (311 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage02 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 439, by omega⟩
      have heq : 439 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (439 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage03 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 567, by omega⟩
      have heq : 567 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (567 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage04 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 695, by omega⟩
      have heq : 695 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (695 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage05 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 823, by omega⟩
      have heq : 823 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (823 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage06 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 951, by omega⟩
      have heq : 951 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (951 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage07 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1079, by omega⟩
      have heq : 1079 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1079 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage08 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1207, by omega⟩
      have heq : 1207 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1207 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage09 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1335, by omega⟩
      have heq : 1335 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1335 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage10 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1463, by omega⟩
      have heq : 1463 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1463 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage11 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1591, by omega⟩
      have heq : 1591 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1591 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage12 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1719, by omega⟩
      have heq : 1719 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1719 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage13 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1847, by omega⟩
      have heq : 1847 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1847 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage14 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 1975, by omega⟩
      have heq : 1975 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (1975 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage15 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2103, by omega⟩
      have heq : 2103 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2103 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage16 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2231, by omega⟩
      have heq : 2231 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2231 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage17 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2359, by omega⟩
      have heq : 2359 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2359 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage18 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2487, by omega⟩
      have heq : 2487 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2487 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage19 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2615, by omega⟩
      have heq : 2615 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2615 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage20 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 128 := ⟨p - 2743, by omega⟩
      have heq : 2743 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2743 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage21 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot
    · let hj : Fin 101 := ⟨p - 2871, by omega⟩
      have heq : 2871 + hj.val = p := by dsimp [hj]; omega
      have hcop' : (2871 + hj.val).Coprime (Nat.factorial 54) := by
        rw [heq]
        exact hcop
      have h := primePowerPrefixCoverage22 hj hcop'
      rw [heq] at h
      exact h.resolve_right hnot

theorem primePowerPrefixRow_noPrimePow {row : PrimePowerPrefixRow}
    (hcheck : primePowerPrefixRowCheck row = true) :
    ¬ IsPrimePow (Nat.fib (primePowerPrefixIndex row)) := by
  cases row with
  | unit p =>
      simp [primePowerPrefixRowCheck] at hcheck
      rw [Nat.fastFib_eq] at hcheck
      change ¬ IsPrimePow (Nat.fib p)
      rw [hcheck]
      exact not_isPrimePow_one
  | divisor p d =>
      have hrow : 1 < d ∧ d < Nat.fastFib p ∧ Nat.fastFib p % d = 0 ∧
          Nat.gcd d (Nat.fastFib p / d) = 1 := by
        simpa [primePowerPrefixRowCheck] using hcheck
      rw [← Nat.fastFib_eq]
      apply noPrimePowerOfCoprimeFactorPair (n := Nat.fastFib p) (d := d)
        (Nat.dvd_of_mod_eq_zero hrow.2.2.1) hrow.1 ?_ hrow.2.2.2
      have hq : d ∣ Nat.fastFib p := Nat.dvd_of_mod_eq_zero hrow.2.2.1
      have hmul : Nat.fastFib p = d * (Nat.fastFib p / d) := (Nat.mul_div_cancel' hq).symm
      have hquotpos : 0 < Nat.fastFib p / d := Nat.div_pos (by omega) (by omega)
      by_contra hquot
      have hquotle : Nat.fastFib p / d ≤ 1 := by omega
      have : Nat.fastFib p / d = 1 := by omega
      rw [this, Nat.mul_one] at hmul
      omega
  | fermat p a g =>
      have hrow : Nat.gcd a (Nat.fastFib p) = 1 ∧
          Nat.gcd ((lucasPowBits (a : ZMod (Nat.fastFib p))
            (Nat.fastFib p - 1).bits).val - 1) (Nat.fastFib p) = g ∧
          (g = 1 ∨ (1 < g ∧ g < Nat.fastFib p ∧
            Nat.gcd g (Nat.fastFib p / g) = 1)) := by
        simpa [primePowerPrefixRowCheck] using hcheck
      rw [← Nat.fastFib_eq]
      change ¬ IsPrimePow (Nat.fastFib p)
      by_cases hn : 1 < Nat.fastFib p
      · exact noPrimePowerOfFermatSplit hn hrow.1 hrow.2.1 hrow.2.2
      · have hle : Nat.fastFib p ≤ 1 := by omega
        have hsmall : Nat.fastFib p = 0 ∨ Nat.fastFib p = 1 := by omega
        rcases hsmall with hzero | hone
        · rw [hzero]
          exact not_isPrimePow_zero
        · rw [hone]
          exact not_isPrimePow_one

/-- No excluded prime-index Fibonacci value is a prime power. -/
theorem noPrimePowerAtBadPrimeIndex {p : ℕ} (hp : p.Prime) (hple : p ≤ 2971)
    (hnot : p ∉ fibPrimeIndicesThrough2971) :
    ¬ IsPrimePow (Nat.fib p) := by
  have hmem := primePowerPrefixRows_complete hp hple hnot
  rw [← primePowerPrefixRows_indices] at hmem
  obtain ⟨row, hrmem, hridx⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp primePowerPrefixRows_check) row hrmem
  have hbad := primePowerPrefixRow_noPrimePow hcheck
  simpa [← hridx] using hbad

/-- Exact prime-power support through index 2971. -/
theorem primePowerFibSupportThrough2971 {n : ℕ} (hn : n ≤ 2971) :
    (IsPrimePow (Nat.fib n)) ↔ n = 6 ∨ n ∈ fibPrimeIndicesThrough2971 := by
  by_cases hsmall : n ≤ 6
  · interval_cases n <;>
      norm_num [Nat.fib] <;> decide +kernel
  · have hlarge : 6 < n := by omega
    constructor
    · intro hpow
      by_cases hprime : n.Prime
      · by_cases hknown : n ∈ fibPrimeIndicesThrough2971
        · exact Or.inr hknown
        · exact ((noPrimePowerAtBadPrimeIndex hprime hn hknown) hpow).elim
      · rcases Nat.even_or_odd n with he | ho
        · exact ((evenCompositeFibNotPrimePow hlarge he) hpow).elim
        · exact ((oddCompositeFibNotPrimePow hlarge ho hprime) hpow).elim
    · rintro (rfl | hknown)
      · omega
      · have hp := (fib_prime_indices_through_2971 n hn).2 hknown
        exact hp.isPrimePow

end MathGacha
