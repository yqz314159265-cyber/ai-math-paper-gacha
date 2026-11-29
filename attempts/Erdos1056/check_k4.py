#!/usr/bin/env python3
"""Linear residue-bucket scan and interval witnesses for Erdős 1056."""

from collections import defaultdict
from math import prod


def primes_upto(limit: int) -> list[int]:
    sieve = bytearray(b"\x01") * (limit + 1)
    if limit >= 0:
        sieve[0] = 0
    if limit >= 1:
        sieve[1] = 0
    for d in range(2, int(limit**0.5) + 1):
        if sieve[d]:
            start = d * d
            count = (limit - start) // d + 1
            sieve[start : limit + 1 : d] = b"\x00" * count
    return [p for p, is_prime in enumerate(sieve) if is_prime]


def factorial_residue_buckets(p: int) -> dict[int, list[int]]:
    """Bucket every n in [0,p) by n! mod p in one linear pass."""
    buckets: dict[int, list[int]] = defaultdict(list)
    residue = 1  # 0! mod p
    for n in range(p):
        buckets[residue].append(n)
        residue = residue * (n + 1) % p
    return dict(buckets)


def boundary_witness(indices: list[int]) -> tuple[int, ...]:
    """Convert equal factorial indices n! into half-open interval boundaries."""
    return tuple(n + 1 for n in indices)


def verify_witness(p: int, indices: list[int]) -> list[int]:
    boundaries = boundary_witness(indices)
    assert len(indices) >= 2
    assert all(a < b for a, b in zip(boundaries, boundaries[1:]))
    assert 1 <= boundaries[0] and boundaries[-1] <= p
    factorial_residues = [factorial_mod(n, p) for n in indices]
    assert len(set(factorial_residues)) == 1
    products = [prod(range(a, b)) for a, b in zip(boundaries, boundaries[1:])]
    assert all(value % p == 1 for value in products)
    return products


def factorial_mod(n: int, p: int) -> int:
    value = 1
    for d in range(1, n + 1):
        value = value * d % p
    return value


def main() -> None:
    # Check every prime up to 71; p=71 is the first in this scan with k=6.
    best_k = 0
    best = None
    for p in primes_upto(71):
        buckets = factorial_residue_buckets(p)
        residue, indices = max(buckets.items(), key=lambda item: len(item[1]))
        k = len(indices) - 1
        if k > best_k:
            best_k, best = k, (p, residue, indices)
    assert best == (71, 70, [7, 9, 19, 51, 61, 63, 70])

    p = 71
    residue, all_indices = best[1], best[2]
    print(f"scan: all primes p <= 71; best k={best_k}, p={p}")
    print(f"maximal residue bucket: {residue} <- factorial indices {all_indices}")
    for k in range(2, best_k + 1):
        indices = all_indices[: k + 1]
        boundaries = boundary_witness(indices)
        products = verify_witness(p, indices)
        print(
            f"k={k}: indices={indices}; boundaries={boundaries}; "
            f"interval products mod {p}={[x % p for x in products]}"
        )

    # The original p=17, k=4 witness, retained as a regression check.
    p17_indices = [0, 1, 5, 11, 15]
    assert factorial_residue_buckets(17)[1] == p17_indices
    assert verify_witness(17, p17_indices) == [1, 120, 332640, 32760]
    print("regression: p=17, k=4, boundaries=(1, 2, 6, 12, 16), all residues 1")


if __name__ == "__main__":
    main()
