import Gacha.IndexResidue
import Mathlib.Tactic

namespace MathGacha

/-- The prime index itself never divides its Fibonacci value: modulo the index,
the value is the nonzero quadratic character of five. -/
theorem primeIndex_not_dvd_fib {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    ¬ p ∣ Nat.fib p := by
  let : Fact p.Prime := ⟨hp⟩
  have hsign := fib_prime_index_eq_one_or_neg_one hp (by omega) (by omega)
  intro hdiv
  have hz : (Nat.fib p : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff (Nat.fib p) p).2 hdiv
  rcases hsign with h | h
  · rw [h] at hz
    norm_num at hz
  · rw [h] at hz
    norm_num at hz

/-- For every divisor `d` of `F_p`, the complementary cofactor has a forced
residue modulo the prime index. This applies to arbitrary divisors, not only
prime factors or the small linear boundary candidates. -/
theorem primeIndex_cofactorResidue {p d : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p)
    (hd : d ∣ Nat.fib p) :
    ((Nat.fib p / d : ℕ) : ZMod p) =
      (legendreSym p 5 : ZMod p) * (d : ZMod p)⁻¹ := by
  have hd0 : (d : ZMod p) ≠ 0 := by
    intro hz
    have hpd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp hz
    exact primeIndex_not_dvd_fib hp hp5 (dvd_trans hpd hd)
  have hmulNat : d * (Nat.fib p / d) = Nat.fib p := Nat.mul_div_cancel' hd
  have hmul : (d : ZMod p) * ((Nat.fib p / d : ℕ) : ZMod p) =
      (Nat.fib p : ZMod p) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ZMod p)) hmulNat
  calc
    ((Nat.fib p / d : ℕ) : ZMod p) =
        ((d : ZMod p)⁻¹ * (d : ZMod p)) *
          ((Nat.fib p / d : ℕ) : ZMod p) := by
      rw [inv_mul_cancel₀ hd0]
      ring
    _ = (d : ZMod p)⁻¹ *
        ((d : ZMod p) * ((Nat.fib p / d : ℕ) : ZMod p)) := by ring
    _ = (d : ZMod p)⁻¹ * (Nat.fib p : ZMod p) := by rw [hmul]
    _ = (d : ZMod p)⁻¹ * (legendreSym p 5 : ZMod p) := by
      rw [fib_prime_index_eq_legendre hp (by omega) (by omega)]
    _ = (legendreSym p 5 : ZMod p) * (d : ZMod p)⁻¹ := by ring

/-- If a known factor is `+1 mod p`, its cofactor keeps the Fibonacci sign. -/
theorem primeIndex_cofactorResidue_of_add_one {p d k : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p) (hd : d ∣ Nat.fib p)
    (hshape : d = k * p + 1) :
    ((Nat.fib p / d : ℕ) : ZMod p) = (legendreSym p 5 : ZMod p) := by
  have hres := primeIndex_cofactorResidue hp hp5 hd
  have hdcast : (d : ZMod p) = 1 := by simp [hshape]
  calc
    ((Nat.fib p / d : ℕ) : ZMod p) =
        (legendreSym p 5 : ZMod p) * (d : ZMod p)⁻¹ := hres
    _ = (legendreSym p 5 : ZMod p) := by rw [hdcast]; simp

/-- If a known factor is `-1 mod p`, its cofactor has the opposite sign. -/
theorem primeIndex_cofactorResidue_of_sub_one {p d k : ℕ} [Fact p.Prime]
    (hp : p.Prime) (hp5 : 5 < p) (hd : d ∣ Nat.fib p)
    (hshape : d + 1 = k * p) :
    ((Nat.fib p / d : ℕ) : ZMod p) = -(legendreSym p 5 : ZMod p) := by
  have hres := primeIndex_cofactorResidue hp hp5 hd
  have hdcast : (d : ZMod p) = -1 := by
    have hc : (d : ZMod p) + 1 = (k : ZMod p) * (p : ZMod p) := by
      simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod p)) hshape
    have hpcast : (p : ZMod p) = 0 := by simp
    rw [hpcast, mul_zero] at hc
    linear_combination hc
  calc
    ((Nat.fib p / d : ℕ) : ZMod p) =
        (legendreSym p 5 : ZMod p) * (d : ZMod p)⁻¹ := hres
    _ = -(legendreSym p 5 : ZMod p) := by rw [hdcast]; simp

/-- Modulo `p^2`, the inverse of `1 + k*p` is explicitly `1 - k*p`.
Consequently a cofactor paired with a divisor of this shape is determined
modulo `p^2`, with no modular inverse or finite-field computation required. -/
theorem cofactorResidue_modPrimeSq_of_add_one {p d k : ℕ}
    (hd : d ∣ Nat.fib p) (hshape : d = k * p + 1) :
    ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) =
      (Nat.fib p : ZMod (p ^ 2)) *
        (1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have hp2zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdcast : (d : ZMod (p ^ 2)) =
      1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    rw [hshape]
    push_cast
    ring
  have hinv :
      (1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 1 := by
    calc
      _ = 1 - ((k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 := by ring
      _ = 1 := by rw [mul_pow, hp2zero]; simp
  have hmulNat : d * (Nat.fib p / d) = Nat.fib p := Nat.mul_div_cancel' hd
  have hmul : (d : ZMod (p ^ 2)) *
      ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) = (Nat.fib p : ZMod (p ^ 2)) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hmulNat
  calc
    ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) =
        ((1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) *
            ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) := by rw [hinv]; ring
    _ = (1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        ((1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((Nat.fib p / d : ℕ) : ZMod (p ^ 2))) := by ring
    _ = (1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (Nat.fib p : ZMod (p ^ 2)) := by rw [← hdcast, hmul]
    _ = (Nat.fib p : ZMod (p ^ 2)) *
        (1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by ring

/-- The matching formula for `d = k*p - 1`: the cofactor is
`-F_p*(1+k*p)` modulo `p^2`. -/
theorem cofactorResidue_modPrimeSq_of_sub_one {p d k : ℕ}
    (hd : d ∣ Nat.fib p) (hshape : d + 1 = k * p) :
    ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) =
      -((Nat.fib p : ZMod (p ^ 2)) *
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by
  have hp2zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hdcast : (d : ZMod (p ^ 2)) =
      -1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    have hc : (d : ZMod (p ^ 2)) + 1 =
        (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hshape
    linear_combination hc
  have hinv :
      (-1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (-1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = 1 := by
    calc
      _ = 1 - ((k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ^ 2 := by ring
      _ = 1 := by rw [mul_pow, hp2zero]; simp
  have hmulNat : d * (Nat.fib p / d) = Nat.fib p := Nat.mul_div_cancel' hd
  have hmul : (d : ZMod (p ^ 2)) *
      ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) = (Nat.fib p : ZMod (p ^ 2)) := by
    simpa only [Nat.cast_mul] using
      congrArg (fun n : ℕ => (n : ZMod (p ^ 2))) hmulNat
  calc
    ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) =
        ((-1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          (-1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) *
            ((Nat.fib p / d : ℕ) : ZMod (p ^ 2)) := by rw [hinv]; ring
    _ = (-1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        ((-1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((Nat.fib p / d : ℕ) : ZMod (p ^ 2))) := by ring
    _ = (-1 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (Nat.fib p : ZMod (p ^ 2)) := by rw [← hdcast, hmul]
    _ = -((Nat.fib p : ZMod (p ^ 2)) *
        (1 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))) := by ring

/-- A factor with sign `s` and multiplier `k` is represented as
`s * (1 + s*p*k)` modulo `p^2`. -/
def signedMultiplierFactor {R : Type*} [CommRing R] (p : R) (z : R × R) : R :=
  z.1 * (1 + z.1 * p * z.2)

/-- First-order product expansion when `p^2=0`: a full factor list carries the
weighted signed multiplier sum `Σ s_i*k_i`, not just the parity of its signs.
For Fibonacci factors, `s_i=1` corresponds to `q_i=k_i*p+1`, while
`s_i=-1` corresponds to `q_i+1=k_i*p`. -/
theorem signedMultiplierProduct_modSq {R : Type*} [CommRing R] (p : R)
    (hp2 : p ^ 2 = 0) (xs : List (R × R)) :
    (xs.map (signedMultiplierFactor p)).prod =
      (xs.map Prod.fst).prod *
        (1 + p * (xs.map fun z => z.1 * z.2).sum) := by
  induction xs with
  | nil => simp
  | cons z xs ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [ih]
    have hz : signedMultiplierFactor p z =
        z.1 * (1 + p * (z.1 * z.2)) := by
      change z.1 * (1 + z.1 * p * z.2) = _
      ring
    rw [hz]
    have hlinear (u v : R) :
        (1 + p * u) * (1 + p * v) = 1 + p * (u + v) := by
      calc
        (1 + p * u) * (1 + p * v) =
            1 + p * u + p * v + p ^ 2 * (u * v) := by ring
        _ = 1 + p * (u + v) := by rw [hp2]; ring
    calc
      (z.1 * (1 + p * (z.1 * z.2))) *
          ((xs.map Prod.fst).prod *
            (1 + p * (xs.map fun y => y.1 * y.2).sum)) =
        (z.1 * (xs.map Prod.fst).prod) *
          ((1 + p * (z.1 * z.2)) *
            (1 + p * (xs.map fun y => y.1 * y.2).sum)) := by ring
      _ = (z.1 * (xs.map Prod.fst).prod) *
          (1 + p * ((z.1 * z.2) + (xs.map fun y => y.1 * y.2).sum)) := by
        rw [hlinear]

/-- Small exact cofactor certificate: `F_19 = 37 * 113`, and the quotient by
37 is `-1 mod 19`, as forced by the generic theorem. -/
theorem fib19_factorization : Nat.fib 19 = 37 * 113 := by
  have h : Nat.fastFib 19 = 37 * 113 := by decide +kernel
  rw [Nat.fastFib_eq] at h
  exact h

theorem fib19_dvd_37 : 37 ∣ Nat.fib 19 := by
  norm_num [fib19_factorization]

theorem fib19_cofactor_residue : Nat.fib 19 / 37 % 19 = 18 := by
  norm_num [fib19_factorization]

/-- A pair can pass the first-order residue test and fail the p-squared test:
for p=13, 53≡1 and 103≡−1 modulo 13, so their product is 1 modulo 13,
matching F_13; modulo 169, F_13=64 while 53*103=51. -/
theorem fib13_candidate_pair_shapes :
    53 = 4 * 13 + 1 ∧ 103 + 1 = 8 * 13 ∧ Nat.Prime 53 ∧ Nat.Prime 103 := by
  norm_num

theorem fib13_candidate_pair_passes_mod13_fails_mod169 :
    Nat.fib 13 % 13 = (53 * 103) % 13 ∧
      Nat.fib 13 % 169 ≠ (53 * 103) % 169 := by
  have h13 : Nat.fib 13 = 233 := by
    rw [← Nat.fastFib_eq]
    decide +kernel
  rw [h13]
  norm_num

end MathGacha
