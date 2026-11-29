#!/usr/bin/env python3
"""Bounded exact search for H(a,b)=2 with a^2+b^2 a square.

After t = a + 2b, H(a,b) becomes
    f_b(t) = t^3 - 15 b^2 t + 20 b^3.
For each fixed b this cubic is monotone on the three integer intervals
cut out by its derivative roots +/-sqrt(5)|b|.  We binary-search those
intervals using integer arithmetic only.
"""

from math import isqrt
from time import perf_counter


def f_value(t: int, b: int) -> int:
    return t * t * t - 15 * b * b * t + 20 * b * b * b


def lower_bound_monotone(lo: int, hi: int, b: int, increasing: bool) -> int | None:
    """Find integer t in [lo, hi] with f_b(t)=2 on a monotone interval."""
    target = 2
    if lo > hi:
        return None
    sign = 1 if increasing else -1
    target *= sign
    left, right = lo, hi + 1
    while left < right:
        mid = (left + right) // 2
        if sign * f_value(mid, b) < target:
            left = mid + 1
        else:
            right = mid
    if left <= hi and f_value(left, b) == 2:
        return left
    return None


def roots_for_b(b: int) -> list[tuple[int, int]]:
    """Return (a,t) with t=a+2b and H(a,b)=2, without a search cutoff."""
    # Cauchy's bound for roots of t^3 - 15 b^2 t + (20 b^3 - 2).
    bound = 1 + max(15 * b * b, abs(20 * b * b * b - 2))
    floor_sqrt = isqrt(5 * b * b)
    ceil_sqrt = floor_sqrt if floor_sqrt * floor_sqrt == 5 * b * b else floor_sqrt + 1

    intervals = (
        (-bound, -ceil_sqrt, True),
        (-floor_sqrt, floor_sqrt, False),
        (ceil_sqrt, bound, True),
    )
    roots: set[int] = set()
    for lo, hi, increasing in intervals:
        root = lower_bound_monotone(lo, hi, b, increasing)
        if root is not None:
            roots.add(root)
    return [(t - 2 * b, t) for t in sorted(roots)]


def brute_force(limit: int) -> set[tuple[int, int]]:
    return {
        (a, b)
        for b in range(-limit, limit + 1)
        for a in range(-limit, limit + 1)
        if a**3 + 6 * a * a * b - 3 * a * b * b - 2 * b**3 == 2
    }


def is_square_norm(a: int, b: int) -> tuple[bool, int | None]:
    n = a * a + b * b
    z = isqrt(n)
    return z * z == n, (z if z * z == n else None)


def main() -> None:
    small_limit = 250
    brute = brute_force(small_limit)
    monotone_small = {
        (a, b)
        for b in range(-small_limit, small_limit + 1)
        for a, _ in roots_for_b(b)
        if abs(a) <= small_limit
    }
    if brute != monotone_small:
        raise SystemExit(
            f"cross-check failed: brute-only={sorted(brute - monotone_small)}, "
            f"search-only={sorted(monotone_small - brute)}"
        )

    b_limit = 200_000
    start = perf_counter()
    solutions: list[tuple[int, int, int, int | None]] = []
    for b in range(-b_limit, b_limit + 1):
        for a, _ in roots_for_b(b):
            square, z = is_square_norm(a, b)
            solutions.append((a, b, int(square), z))
    elapsed = perf_counter() - start

    print(f"brute-force cross-check: a,b in [-{small_limit},{small_limit}] passed ({len(brute)} roots)")
    print(f"searched b in [-{b_limit},{b_limit}] ({2*b_limit+1} values) in {elapsed:.3f}s")
    print(f"total integer roots: {len(solutions)}")
    print("roots (a,b), square_norm, z:")
    for a, b, square, z in solutions:
        print(f"({a}, {b}), {bool(square)}, {z}")
    passing = [(a, b, z) for a, b, square, z in solutions if square]
    print(f"square-norm roots: {len(passing)}")
    for a, b, z in passing:
        print(f"({a}, {b}), z={z}")


if __name__ == "__main__":
    main()
