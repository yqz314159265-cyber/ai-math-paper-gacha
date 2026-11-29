import Gacha.LucasChecker

namespace MathGacha

/-- Compute successive power traces in a reciprocal quadratic pair, reading
a low-bit-first exponent. -/
def powerTraceBits {R : Type*} [CommRing R] (t : R) : List Bool → R × R
  | [] => (2, t)
  | bit :: bits =>
    let (x,y) := powerTraceBits t bits
    let middle := x*y-t
    if bit then (middle,y*y-2) else (x*x-2,middle)

def binaryPowerTrace {R : Type*} [CommRing R] (t : R) (n : ℕ) : R :=
  (powerTraceBits t n.bits).1

theorem mapPowerTraceBits {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (bs : List Bool) :
    (f (powerTraceBits t bs).1,f (powerTraceBits t bs).2) = powerTraceBits (f t) bs := by
  have hf2 : f 2 = 2 := map_ofNat f 2
  induction bs with
  | nil => simp [powerTraceBits,hf2]
  | cons b bs ih =>
    have hx := congrArg Prod.fst ih
    have hy := congrArg Prod.snd ih
    dsimp only at hx hy
    cases b <;> simp [powerTraceBits,map_sub,map_mul,hx,hy,hf2]

theorem mapBinaryPowerTrace {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (t : R) (n : ℕ) : f (binaryPowerTrace t n) = binaryPowerTrace (f t) n :=
  congrArg Prod.fst (mapPowerTraceBits f t n.bits)

theorem binaryPowerTraceOfPair {R : Type*} [CommRing R] {u v : R}
    (huv : u*v=1) (n : ℕ) : binaryPowerTrace (u+v) n = u^n + v^n := by
  let c (a : ℕ) := u^a + v^a
  have hprod (a : ℕ) : u^a * v^a = 1 := by simp [← mul_pow,huv]
  have heven (a : ℕ) : c a*c a-2=c (2*a) := by
    dsimp only [c]
    rw [two_mul,pow_add,pow_add]
    linear_combination 2 * hprod a
  have hodd (a : ℕ) : c a*c (a+1)-(u+v)=c (2*a+1) := by
    dsimp only [c]
    simp only [two_mul,pow_succ,pow_add]
    linear_combination (u+v) * hprod a
  have hbits (bs : List Bool) :
      powerTraceBits (u+v) bs = (c (bitsValue bs),c (bitsValue bs+1)) := by
    induction bs with
    | nil => simp [bitsValue,powerTraceBits,c]; ring
    | cons b bs ih =>
      cases b with
      | false => simp [bitsValue,powerTraceBits,ih,heven,hodd]
      | true =>
        simp [bitsValue,powerTraceBits,ih,heven,hodd,show 2*(bitsValue bs+1)=2*bitsValue bs+1+1 by omega]
  simpa [binaryPowerTrace,c,lucasBitsValue_bits] using congrArg Prod.fst (hbits n.bits)

end MathGacha
