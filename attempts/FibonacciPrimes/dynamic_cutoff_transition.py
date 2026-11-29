#!/usr/bin/env python3
"""Finite check of the moving-cutoff transition for prime-index Fibonacci weights.

For prime p>5 and Y<6p-1, the existing rank/Frobenius results imply that
the only possible odd prime divisors of F_p below Y are 2p-1 and 4p+1.
Thus the active weight W_Y(p)=prod_{q<=Y, q|F_p} 1/q is exactly the product
over those two candidates. In particular W_Y(p)=1 for Y<2p-1, and it can
first drop at Y=2p-1. This script checks the candidate-divisibility formula
and the resulting dynamic-cutoff bands on a bounded range; it does not prove
the underlying rank theorem or any asymptotic statement.
"""
from __future__ import annotations

import json
from fractions import Fraction
from math import prod
from pathlib import Path

from linear_experiment import fib_mod, primes_through


INDEX_BOUND = 3_000
# Exact cutoff multipliers in tenths, so Y=floor(scale10*p/10) uses integers.
SCALE_TENTHS = (19, 20, 21, 39, 40, 41, 59)


def fib_mod_fast(n: int, m: int) -> int:
    """Fast doubling, returning F_n modulo m."""
    a, b = 0, 1
    for bit in bin(n)[2:]:
        c = a * ((2 * b - a) % m) % m
        d = (a * a + b * b) % m
        a, b = (c, d) if bit == "0" else (d, (c + d) % m)
    return a


def main() -> None:
    prime = primes_through(6 * INDEX_BOUND)
    indices = [p for p in range(11, INDEX_BOUND + 1, 2) if prime[p]]
    rows = []
    first_drop = None
    checked_moduli = 0

    for p in indices:
        q1, q2 = 2 * p - 1, 4 * p + 1
        d1 = bool(prime[q1]) and fib_mod_fast(p, q1) == 0
        d2 = bool(prime[q2]) and fib_mod_fast(p, q2) == 0
        if d1 and (p % 5 not in (2, 4)):
            raise AssertionError((p, q1, "first-boundary residue criterion"))
        checked_moduli += 2

        # Directly inspect every odd prime below the largest tested cutoff.
        max_cutoff = SCALE_TENTHS[-1] * p // 10
        direct = []
        for q in range(3, max_cutoff + 1, 2):
            if prime[q] and fib_mod_fast(p, q) == 0:
                direct.append(q)
        checked_moduli += sum(1 for q in range(3, max_cutoff + 1, 2) if prime[q])
        if any(q not in (q1, q2) for q in direct):
            raise AssertionError((p, max_cutoff, direct, q1, q2))
        if (q1 in direct) != d1 or (q2 in direct) != d2:
            raise AssertionError((p, direct, d1, d2))

        for scale10 in SCALE_TENTHS:
            # The chosen largest scale remains strictly below 6p-1 for p>=11.
            cutoff = scale10 * p // 10
            if cutoff >= 6 * p - 1:
                raise AssertionError((p, scale10, cutoff))
            active = [q for q in direct if q <= cutoff]
            actual = Fraction(1, prod(active))
            expected = [q for q, divides in ((q1, d1), (q2, d2))
                        if q <= cutoff and divides]
            if active != expected:
                raise AssertionError((p, scale10, active, expected))
            if cutoff < q1 and actual != 1:
                raise AssertionError((p, scale10, "weight below 2p-1"))
            if q1 <= cutoff < q2 and actual != (Fraction(1, q1) if d1 else 1):
                raise AssertionError((p, scale10, "first transition band"))
            if q2 <= cutoff < 6 * p - 1:
                expected = Fraction(1, q1 if d1 else 1) * Fraction(1, q2 if d2 else 1)
                if actual != expected:
                    raise AssertionError((p, scale10, "second transition band"))

        if d1 and first_drop is None:
            first_drop = {"index_p": p, "cutoff": q1, "factor_q": q1,
                          "weight_at_threshold": f"1/{q1}", "p_mod_5": p % 5}

    # Summaries by dynamic scale emphasize the discontinuous cutoff transition.
    summaries = []
    for scale10 in SCALE_TENTHS:
        reaches_q1 = reaches_q2 = count_q1 = count_q2 = 0
        mass_q1 = mass_q2 = Fraction(0)
        for p in indices:
            cutoff = scale10 * p // 10
            q1 = 2 * p - 1
            q2 = 4 * p + 1
            d1 = bool(prime[q1]) and fib_mod_fast(p, q1) == 0
            d2 = bool(prime[q2]) and fib_mod_fast(p, q2) == 0
            reaches_q1 += int(cutoff >= q1)
            reaches_q2 += int(cutoff >= q2)
            if cutoff >= q1 and d1:
                count_q1 += 1
                mass_q1 += Fraction(1, q1)
            if cutoff >= q2 and d2:
                count_q2 += 1
                mass_q2 += Fraction(1, q2)
        summaries.append({
            "cutoff_scale_tenths": scale10,
            "prime_indices_reaching_2p_minus_1": reaches_q1,
            "indices_where_2p_minus_1_is_active": count_q1,
            "reciprocal_mass_from_2p_minus_1": f"{float(mass_q1):.12g}",
            "prime_indices_reaching_4p_plus_1": reaches_q2,
            "indices_where_4p_plus_1_is_active": count_q2,
            "reciprocal_mass_from_4p_plus_1": f"{float(mass_q2):.12g}",
        })

    result = {
        "scope": f"prime indices 11 <= p <= {INDEX_BOUND}; all tests exact modular arithmetic",
        "factorization_free": True,
        "directly_checked_prime_moduli": checked_moduli,
        "cutoff_scales_tenths": list(SCALE_TENTHS),
        "first_observed_drop": first_drop,
        "dynamic_scale_summaries": summaries,
        "mathematical_input": "Existing theorem: for p>5 every prime q|F_p satisfies q>=2p-1; if 2p-1 does not divide F_p, then the next possible prime factor is >=4p+1, and below 6p-1 the only candidates are 2p-1 and 4p+1.",
        "limitation": "A bounded check of the cutoff transition only; it supplies no density result for prime pairs or Fibonacci-prime infinitude.",
    }
    out = json.dumps(result, indent=2) + "\n"
    Path(__file__).with_name("dynamic_cutoff_transition_results.json").write_text(out, encoding="utf-8")
    print(out, end="")


if __name__ == "__main__":
    main()
