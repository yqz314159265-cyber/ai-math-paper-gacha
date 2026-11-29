/-
Copyright 2026 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
The definitions are reproduced from the pinned FormalConjectures/OEIS/242174.lean.
-/
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic

open Finset

namespace OeisA242174

def franel (r n : ℕ) : ℕ :=
  ∑ k ∈ range (n + 1), n.choose k ^ r

def primitivePrimeDivisorFranel (r n : ℕ) : ℕ :=
  let b := franel r
  ((b n).primeFactorsList.filter fun p =>
    (List.range' 1 (n - 1)).all fun k => !(p ∣ b k)).head?.getD 1

def EventualPrimitive : Prop :=
  ∀ (r : ℕ), 2 < r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → primitivePrimeDivisorFranel r n ≠ 1

end OeisA242174
