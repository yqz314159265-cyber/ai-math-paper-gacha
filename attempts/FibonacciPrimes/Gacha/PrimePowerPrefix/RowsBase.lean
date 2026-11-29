import Gacha.LucasChecker
import Gacha.PrimePowerMultiplier
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace MathGacha

inductive PrimePowerPrefixRow where
  | unit (p : ℕ)
  | divisor (p d : ℕ)
  | fermat (p a g : ℕ)
  deriving DecidableEq, Repr

/-- Check one arithmetic witness against Lean's fast Fibonacci and binary modular power. -/
def primePowerPrefixRowCheck : PrimePowerPrefixRow → Bool
  | .unit p => decide (Nat.fastFib p = 1)
  | .divisor p d =>
      let n := Nat.fastFib p
      decide (1 < d ∧ d < n ∧ n % d = 0 ∧ Nat.gcd d (n / d) = 1)
  | .fermat p a g =>
      let n := Nat.fastFib p
      let r := (lucasPowBits (a : ZMod n) (n - 1).bits).val
      decide (Nat.gcd a n = 1 ∧ Nat.gcd (r - 1) n = g ∧
        (g = 1 ∨ (1 < g ∧ g < n ∧ Nat.gcd g (n / g) = 1)))

/-- A prime power cannot have a coprime proper divisor pair. -/
theorem noPrimePowerOfCoprimeFactorPair {n d : ℕ} (hd : d ∣ n)
    (hdgt : 1 < d) (hquotgt : 1 < n / d) (hcop : Nat.gcd d (n / d) = 1) :
    ¬ IsPrimePow n := by
  intro hpow
  rcases (isPrimePow_nat_iff n).mp hpow with ⟨q, e, hq, he, hqe⟩
  have hqd : q ∣ d :=
    primeBaseDvdDivisor (e := e) hq hdgt (by simpa [hqe] using hd)
  have hquotdiv : n / d ∣ n := Nat.div_dvd_of_dvd hd
  have hqquot : q ∣ n / d :=
    primeBaseDvdDivisor (e := e) hq hquotgt (by simpa [hqe] using hquotdiv)
  have hqgcd : q ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hqd hqquot
  rw [hcop] at hqgcd
  exact hq.ne_one (Nat.dvd_one.mp hqgcd)

/-- A Fermat residue and either a trivial gcd or a coprime proper split rule
out prime powers. -/
theorem noPrimePowerOfFermatSplit {n a g : ℕ} (hn : 1 < n)
    (ha : Nat.gcd a n = 1)
    (hg : Nat.gcd ((lucasPowBits (a : ZMod n) (n - 1).bits).val - 1) n = g)
    (hgsplit : g = 1 ∨ (1 < g ∧ g < n ∧ Nat.gcd g (n / g) = 1)) :
    ¬ IsPrimePow n := by
  intro hpow
  rcases (isPrimePow_nat_iff n).mp hpow with ⟨q, e, hq, he, hqe⟩
  have hqn : q ∣ n := by rw [← hqe]; exact dvd_pow_self q (by omega)
  have hqan : ¬ q ∣ a := by
    intro hqa
    have : q ∣ Nat.gcd a n := Nat.dvd_gcd hqa hqn
    rw [ha] at this
    exact hq.ne_one (Nat.dvd_one.mp this)
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero n := ⟨by omega⟩
  have hqexp : q - 1 ∣ n - 1 := by
    have hbase : q ≡ 1 [MOD (q - 1)] := by
      have hbase' : 1 ≡ q [MOD (q - 1)] :=
        (Nat.modEq_iff_dvd' hq.one_lt.le).2 (by simp)
      exact hbase'.symm
    have hpowmod : q ^ e ≡ 1 [MOD (q - 1)] := by
      simpa using hbase.pow e
    have hnmod : n ≡ 1 [MOD (q - 1)] := by simpa [hqe] using hpowmod
    exact (Nat.modEq_iff_dvd' (by omega : 1 ≤ n)).mp hnmod.symm
  rcases hqexp with ⟨k, hk⟩
  have haz : (a : ZMod q) ≠ 0 := by
    intro hz
    exact hqan ((ZMod.natCast_eq_zero_iff a q).mp hz)
  have hfermat := ZMod.pow_card_sub_one_eq_one (p := q) (a := (a : ZMod q)) haz
  have hpowq : (a : ZMod q) ^ (n - 1) = 1 := by
    rw [hk, pow_mul, hfermat]
    simp
  let r := (lucasPowBits (a : ZMod n) (n - 1).bits).val
  have hrZ : (r : ZMod n) = lucasPowBits (a : ZMod n) (n - 1).bits := by
    simp [r]
  have hrpow : (r : ZMod n) = (a : ZMod n) ^ (n - 1) := by
    rw [hrZ, lucasPowBits_nat_correct]
  have hrModN : r ≡ a ^ (n - 1) [MOD n] :=
    (ZMod.natCast_eq_natCast_iff r (a ^ (n - 1)) n).mp (by simpa only [Nat.cast_pow] using hrpow)
  have hrModQ : r ≡ a ^ (n - 1) [MOD q] := hrModN.of_dvd hqn
  have hpowModQ : a ^ (n - 1) ≡ 1 [MOD q] :=
    (ZMod.natCast_eq_natCast_iff (a ^ (n - 1)) 1 q).mp (by simpa only [Nat.cast_pow,Nat.cast_one] using hpowq)
  have hrOne : r ≡ 1 [MOD q] := hrModQ.trans hpowModQ
  have hrmod : r % q = 1 := by
    change r % q = 1 % q at hrOne
    rw [Nat.mod_eq_of_lt hq.one_lt] at hrOne
    exact hrOne
  have hrpos : 1 ≤ r := by
    by_contra hnot
    have hrzero : r = 0 := by omega
    simp [hrzero] at hrmod
  have hqmod : q ∣ r - 1 := (Nat.modEq_iff_dvd' hrpos).mp hrOne.symm
  have hqg : q ∣ g := by
    rw [← hg]
    exact Nat.dvd_gcd hqmod hqn
  rcases hgsplit with hgone | ⟨hglo, hghi, hgc⟩
  · rw [hgone] at hqg
    exact hq.ne_one (Nat.dvd_one.mp hqg)
  · have hgN : g ∣ n := hg ▸ Nat.gcd_dvd_right _ _
    have hquot : 1 < n / g := by
      by_contra! hb
      have hh := Nat.mul_le_mul_left g hb
      rw [Nat.mul_div_cancel' hgN, Nat.mul_one] at hh
      omega
    exact noPrimePowerOfCoprimeFactorPair hgN hglo hquot hgc hpow

end MathGacha
