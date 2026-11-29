#!/usr/bin/env python3
"""Independent modular-multiplication replay of k=6 and published k=14 data."""

from __future__ import annotations

from math import isqrt


K6_P = 71
K6_FACTORIALS = [7, 9, 19, 51, 61, 63, 70]

# J. K. Andersen's 2007 entry in Prime Puzzles problem 27 gives these as the
# fourteen inclusive intervals modulo 10428007.
K14_P = 10_428_007
K14_FACTORIALS = [
    816_488,
    1_251_081,
    3_384_225,
    4_112_650,
    4_237_275,
    4_431_559,
    4_467_010,
    4_835_062,
    7_328_694,
    7_385_077,
    7_415_726,
    8_460_938,
    8_689_396,
    9_295_594,
    9_661_614,
]


def is_prime_trial(n: int) -> tuple[bool, int]:
    """Exact trial-division primality check; return result and tested divisors."""
    if n < 2:
        return False, 0
    tests = 0
    for d in range(2, isqrt(n) + 1):
        tests += 1
        if n % d == 0:
            return False, tests
    return True, tests


def replay_factorial_and_segments(p: int, factorial_indices: list[int]):
    """One pass using only r <- r*n mod p; also check each quotient interval."""
    assert factorial_indices == sorted(set(factorial_indices))
    max_n = factorial_indices[-1]
    selected = set(factorial_indices)
    factorial_residues: dict[int, int] = {}
    interval_products: list[int] = []
    factorial_residue = 1  # 0! mod p
    segment_residue = 1
    first = factorial_indices[0]

    for n in range(1, max_n + 1):
        factorial_residue = (factorial_residue * n) % p
        if n == first:
            factorial_residues[n] = factorial_residue
            segment_residue = 1
            continue
        segment_residue = (segment_residue * n) % p
        if n in selected:
            factorial_residues[n] = factorial_residue
            interval_products.append(segment_residue)
            segment_residue = 1

    return factorial_residues, interval_products


def check_case(label: str, p: int, factorial_indices: list[int], expected_residue: int | None = None):
    prime, trial_count = is_prime_trial(p)
    assert prime
    assert factorial_indices[-1] < p
    residues, interval_products = replay_factorial_and_segments(p, factorial_indices)
    residue_set = set(residues.values())
    assert len(residue_set) == 1
    common = next(iter(residue_set))
    if expected_residue is not None:
        assert common == expected_residue
    assert interval_products == [1] * (len(factorial_indices) - 1)

    # ModEq criterion translates q_i! equality to half-open boundaries q_i+1.
    boundaries = [q + 1 for q in factorial_indices]
    assert boundaries[0] >= 1 and boundaries[-1] <= p
    assert boundaries == sorted(set(boundaries))
    print(f"{label}: p={p}; prime=True by trial division through {isqrt(p)} ({trial_count} divisors)")
    print(f"  factorial indices={factorial_indices}")
    print(f"  factorial residues mod p={list(residues.values())}")
    print(f"  half-open boundaries={boundaries}")
    print(f"  interval products mod p={interval_products}")


def main() -> None:
    check_case("k6", K6_P, K6_FACTORIALS, expected_residue=70)
    check_case("k14", K14_P, K14_FACTORIALS, expected_residue=8_978_998)


if __name__ == "__main__":
    main()
