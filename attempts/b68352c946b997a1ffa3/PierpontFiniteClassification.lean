import PierpontLucasCertificate

namespace PierpontExponentObstruction

open MathGacha

def pierpontRowPositiveKey : PierpontRow → Option (ℕ × ℕ)
  | .prime a b _ => some (a,b)
  | .composite _ _ _ => none

def pierpontPrimeKeys : List (ℕ × ℕ) := pierpontRows.filterMap pierpontRowPositiveKey

theorem mem_pierpontPrimeKeys_iff {a b : ℕ} :
    (a,b) ∈ pierpontPrimeKeys ↔ ∃ c, PierpontRow.prime a b c ∈ pierpontRows := by
  constructor
  · intro h
    rcases List.mem_filterMap.mp h with ⟨r, hr, hmap⟩
    cases r with
    | prime a' b' c =>
        simp only [pierpontRowPositiveKey, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨rfl, rfl⟩
        exact ⟨c, hr⟩
    | composite a' b' f =>
        simp [pierpontRowPositiveKey] at hmap
  · rintro ⟨c, hc⟩
    apply List.mem_filterMap.mpr
    exact ⟨PierpontRow.prime a b c, hc, rfl⟩

theorem pierpontPrimeKeys_count : pierpontPrimeKeys.length = 77 := by
  decide +kernel

theorem pierpontCandidate_prime_iff_key_mem {a b : ℕ} (ha : a ≤ 20) (hb : b ≤ 20) :
    (pierpontCandidate a b).Prime ↔ (a,b) ∈ pierpontPrimeKeys := by
  rw [mem_pierpontPrimeKeys_iff]
  constructor
  · intro hp
    have hexpected : (a,b) ∈ pierpontExpectedKeys := by
      simp [pierpontExpectedKeys, show a < 21 by omega, show b < 21 by omega]
    have hrows : (a,b) ∈ pierpontRows.map pierpontRowKey := by
      rw [pierpontRows_cover]
      exact hexpected
    rcases List.mem_map.mp hrows with ⟨r, hr, hkey⟩
    cases r with
    | prime a' b' c =>
        simp only [pierpontRowKey, Prod.mk.injEq] at hkey
        rcases hkey with ⟨haeq, hbeq⟩
        subst a'
        subst b'
        exact ⟨c, hr⟩
    | composite a' b' f =>
        simp only [pierpontRowKey, Prod.mk.injEq] at hkey
        rcases hkey with ⟨haeq, hbeq⟩
        subst a'
        subst b'
        have hcert := pierpontRows_sound (PierpontRow.composite a b f) hr
        change 1 < f ∧ f < pierpontCandidate a b ∧ f ∣ pierpontCandidate a b at hcert
        rcases hcert with ⟨hf1, hfn, hdiv⟩
        rcases hp.eq_one_or_self_of_dvd f hdiv with h | h <;> omega
  · rintro ⟨c, hc⟩
    have hcert := pierpontRows_sound (PierpontRow.prime a b c) hc
    change c.modulus = pierpontCandidate a b ∧ c.modulus.Prime at hcert
    rw [← hcert.1]
    exact hcert.2

end PierpontExponentObstruction
