"""Exact finite check for a Beurling-boundary example; stdlib only.

Counts exponent vectors, not distinct product values. For generators consisting of
all ordinary primes, every integer has one representation. Adding 4 creates an
additional representation of every multiple of 4, by replacing 2^2 with 4.
"""
from __future__ import annotations

import argparse
from math import isqrt


def primes_upto(n: int) -> list[int]:
    sieve = bytearray(b"\x01") * (n + 1)
    if n >= 0:
        sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [i for i, is_prime in enumerate(sieve) if is_prime]


def exponent_vector_counts(generators: list[int], bound: int) -> list[int]:
    """Return counts by integer value, with one count per exponent vector."""
    if bound < 1:
        return [0] * (bound + 1)
    counts = [0] * (bound + 1)
    counts[1] = 1  # empty exponent vector
    for g in sorted(set(generators)):
        if g < 2:
            raise ValueError("all generators must exceed 1")
        for value in range(g, bound + 1):
            if value % g == 0:
                counts[value] += counts[value // g]
    return counts


def two_adic_order(n: int) -> int:
    order = 0
    while n % 2 == 0:
        order += 1
        n //= 2
    return order


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--bound", type=int, default=5000)
    args = parser.parse_args()
    x = args.bound
    if x < 4:
        raise SystemExit("bound must be at least 4")

    ps = primes_upto(x)
    ordinary = exponent_vector_counts(ps, x)
    plus_four = exponent_vector_counts(ps + [4], x)
    n_prime = sum(ordinary)
    n_plus_four = sum(plus_four)
    lower = x + x // 4

    assert n_prime == x
    assert all(ordinary[n] == 1 for n in range(1, x + 1))
    assert n_plus_four >= lower
    assert all(plus_four[n] == two_adic_order(n) // 2 + 1 for n in range(1, x + 1))

    print(f"X={x}")
    print(f"ordinary prime generators: N(X)={n_prime} (exactly X)")
    print(f"ordinary primes plus generator 4: N(X)={n_plus_four}")
    print(f"proved lower bound X + floor(X/4) = {lower}")
    print(f"excess over X: {n_plus_four - x}")
    print("The finite output illustrates the exact all-X formula; it does not prove the general conjecture.")


if __name__ == "__main__":
    main()
