import Gacha.LucasNonresidue
import Mathlib.Data.Int.Fib.Basic

namespace MathGacha

/-- Iterate the sign change of the Fibonacci sequence modulo a Lucas number.
Both neighbors of an odd multiple of the shift give the residue -1. -/
theorem negOneFibOfAntiperiod {m k n t : ℕ} (ht : Odd t)
    (hshift : ∀ j : ℤ, (Int.fib (j+2*(k:ℤ)) : ZMod m) = -(Int.fib j : ZMod m))
    (hn : n=2*k*t+1 ∨ n+1=2*k*t) : (Nat.fib n : ZMod m) = -1 := by
  have hpow (j : ℤ) (u : ℕ) :
      (Int.fib (j + 2*(k:ℤ)*u):ZMod m) = (-1:ZMod m)^u * (Int.fib j:ZMod m) := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [Nat.cast_succ,show j + 2*(k:ℤ)*(↑u+1) = (j + 2*(k:ℤ)*u)+2*k by ring,
        hshift,ih,pow_succ]
      ring
  have hsign : (-1:ZMod m)^t = -1 := ht.neg_one_pow
  have hw : (Int.fib (n:ℤ) : ZMod m) = -1 := by
    rcases hn with h|h
    · have he : (n:ℤ) = 1+2*(k:ℤ)*t := by exact_mod_cast (by omega : n=1+2*k*t)
      rw [he,hpow,hsign]
      simp
    · have he₀ : (n:ℤ)+1 = 2*(k:ℤ)*t := by exact_mod_cast h
      have he : (n:ℤ) = -1+2*(k:ℤ)*t := by omega
      rw [he,hpow,hsign]
      simp
  simpa only [Int.fib_natCast,Int.cast_natCast] using hw

end MathGacha
