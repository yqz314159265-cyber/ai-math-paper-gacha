#!/usr/bin/env python3
"""Reproducible small probe of active-prime weights on F_p, p prime.

For fixed odd-prime cutoff Y, compare the exact complete-residue average
prod_{q<=Y}(1 - 1/q + 1/q^2) with the weights
prod_{q<=Y, q|F_p} 1/q on prime indices p.  All divisibility checks use
Fibonacci residues, so no large Fibonacci integer is factored.

The rank check tests the identity q|F_p iff rank_q=p for prime p>1.  Its
mathematical explanation is that rank_q divides p and is greater than one.
Consequently, once p exceeds every rank for q<=Y, every such weight is 1.
The finite output is only an implementation check; it is not a model for
prime-index distribution at a growing cutoff.
"""
from __future__ import annotations

import json
from fractions import Fraction
from math import prod
from pathlib import Path


OUT = Path(__file__).with_name("active_weight_prime_index_probe.json")
Y_CUTOFFS = (10, 30, 100, 300, 1000)
P_MAX = 10_000
P_MIN = 101


def primes_up_to(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for p in range(2, int(n**0.5) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, flag in enumerate(sieve) if flag]


def fib_mod(n: int, q: int) -> int:
    a, b = 0, 1
    for _ in range(n):
        a, b = b, (a + b) % q
    return a


def rank_mod_prime(q: int) -> int:
    """Least positive r with F_r == 0 mod q, for prime q >= 3."""
    a, b = 0, 1
    # The state has at most q^2 possibilities; returning to (0,1) is a
    # safeguard against a coding error or an unexpectedly nonperiodic loop.
    for r in range(1, q * q + 2):
        a, b = b, (a + b) % q
        if a == 0:
            return r
        if (a, b) == (0, 1):
            raise AssertionError(f"state returned before finding rank for q={q}")
    raise AssertionError(f"no rank found within finite state bound for q={q}")


def fraction_text(x: Fraction, digits: int = 12) -> str:
    # Decimal conversion only for presentation; all computed means are exact.
    scale = 10**digits
    rounded = (x.numerator * scale * 2 + x.denominator) // (2 * x.denominator)
    return f"{rounded // scale}.{rounded % scale:0{digits}d}"


def main() -> None:
    prime_indices = [p for p in primes_up_to(P_MAX) if p >= P_MIN]
    prime_index_set = set(prime_indices)
    rows: list[dict[str, object]] = []

    for Y in Y_CUTOFFS:
        odd_q = [q for q in primes_up_to(Y) if q > 2]
        ranks = {q: rank_mod_prime(q) for q in odd_q}
        max_rank = max(ranks.values(), default=0)

        # Check the rank criterion directly against modular Fibonacci values.
        rank_identity_checks = 0
        direct_divisors_by_p = {p: [] for p in prime_indices}
        for q in odd_q:
            a, b = 0, 1
            for n in range(P_MAX + 1):
                if n in prime_index_set and a == 0:
                    direct_divisors_by_p[n].append(q)
                a, b = b, (a + b) % q
            for p in prime_indices:
                if (q in direct_divisors_by_p[p]) != (ranks[q] == p):
                    raise AssertionError((Y, p, q, ranks[q]))
                rank_identity_checks += 1

        weights = [
            (p, Fraction(1, prod(direct_divisors_by_p[p])))
            for p in prime_indices
        ]
        observed_mean = sum((w for _, w in weights), Fraction()) / len(weights)
        period_mean = Fraction(1)
        for q in odd_q:
            period_mean *= Fraction(q * q - q + 1, q * q)

        tail_indices = [p for p in prime_indices if p > max_rank]
        tail_all_one = all(not direct_divisors_by_p[p] for p in tail_indices)
        if tail_indices and not tail_all_one:
            raise AssertionError(f"nontrivial weight beyond max rank at Y={Y}")

        rows.append(
            {
                "cutoff_Y": Y,
                "odd_prime_count": len(odd_q),
                "largest_rank_among_q_le_Y": max_rank,
                "prime_index_sample": [P_MIN, P_MAX],
                "sample_prime_index_count": len(prime_indices),
                "rank_identity_checks": rank_identity_checks,
                "indices_with_weight_below_one": sum(bool(ds) for ds in direct_divisors_by_p.values()),
                "sample_mean_weight_exact": f"{observed_mean.numerator}/{observed_mean.denominator}",
                "sample_mean_weight_decimal": fraction_text(observed_mean),
                "complete_period_mean_exact": f"{period_mean.numerator}/{period_mean.denominator}",
                "complete_period_mean_decimal": fraction_text(period_mean),
                "prime_indices_in_sample_above_max_rank": len(tail_indices),
                "all_sampled_tail_weights_equal_one": tail_all_one,
            }
        )

    result = {
        "purpose": "Compare complete-period active-weight averages with prime-index Fibonacci weights at fixed cutoff.",
        "warning": "Finite numerical output only; it does not estimate growing-cutoff distribution or prove Fibonacci-prime infinitude.",
        "method": "Exact rational weights and modular Fibonacci residues; no factorization of F_p.",
        "cutoffs": list(Y_CUTOFFS),
        "prime_index_range": [P_MIN, P_MAX],
        "rows": rows,
    }
    OUT.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
