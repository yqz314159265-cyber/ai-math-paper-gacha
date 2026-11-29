#!/usr/bin/env python3
"""Exact, reproducible finite checks for OEIS A051903 conjecture1.

Uses only the Python standard library. The scan factors every integer independently
through a smallest-prime-factor table and uses exact integer arithmetic throughout.
"""

from __future__ import annotations

from array import array
from collections import Counter
from math import isqrt


LIMIT = 2_000_000


def smallest_prime_factors(limit: int) -> array:
    spf = array("I", range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if spf[p] == p:
            for multiple in range(p * p, limit + 1, p):
                if spf[multiple] == multiple:
                    spf[multiple] = p
    return spf


def factor_data(n: int, spf: array) -> tuple[list[tuple[int, int]], int, int]:
    """Return prime-power factorization, phi(n), and A051903(n)."""
    factors: list[tuple[int, int]] = []
    phi = 1
    max_exponent = 0
    rest = n
    while rest > 1:
        p = spf[rest]
        exponent = 0
        while rest % p == 0:
            rest //= p
            exponent += 1
        factors.append((p, exponent))
        phi *= (p - 1) * p ** (exponent - 1)
        max_exponent = max(max_exponent, exponent)
    return factors, phi, max_exponent


def scan(limit: int = LIMIT) -> dict[str, object]:
    spf = smallest_prime_factors(limit)
    direct_hits: list[int] = []
    lehmer_hits: list[int] = []
    mismatches: list[tuple[int, int, int, int]] = []
    carmichael_count = 0
    squarefree_composites = 0
    max_exponent_counts: Counter[int] = Counter()
    boundary = None

    for n in range(2, limit + 1):
        factors, phi, a_n = factor_data(n, spf)
        max_exponent_counts[a_n] += 1
        composite = len(factors) > 1 or (len(factors) == 1 and factors[0][1] > 1)
        if not composite:
            continue

        if n == 4:
            boundary = {"n": n, "phi": phi, "a_n": a_n, "n_minus_a": n - a_n,
                       "target_divisibility": (n - a_n) % phi == 0,
                       "excluded_by_strict_bound": not (4 < n)}

        if n > 4:
            direct = (n - a_n) % phi == 0
            lehmer = (n - 1) % phi == 0
            if direct:
                direct_hits.append(n)
            if lehmer:
                lehmer_hits.append(n)
            if direct != lehmer:
                mismatches.append((n, a_n, phi, n - 1))

        squarefree = all(exponent == 1 for _, exponent in factors)
        if squarefree:
            squarefree_composites += 1
        if len(factors) >= 3 and squarefree and all((n - 1) % (p - 1) == 0 for p, _ in factors):
            carmichael_count += 1

    assert boundary is not None and boundary["target_divisibility"]
    assert not mismatches
    assert not direct_hits
    assert not lehmer_hits
    return {
        "limit_inclusive": limit,
        "integers_factored": limit - 1,
        "direct_target_hits_for_composite_n_gt_4": direct_hits,
        "lehmer_hits_for_composite_n_gt_4": lehmer_hits,
        "finite_equivalence_mismatches": mismatches,
        "n4_boundary": boundary,
        "squarefree_composites_checked": squarefree_composites,
        "carmichael_numbers_checked_by_korselt": carmichael_count,
        "max_exponent_counts_by_value": dict(sorted(max_exponent_counts.items())),
        "result": "PASS: for every composite 5 <= n <= limit, phi(n) | n-a(n) iff phi(n) | n-1; neither side has a witness in this range.",
    }


if __name__ == "__main__":
    import json

    print(json.dumps(scan(), indent=2, sort_keys=True))
