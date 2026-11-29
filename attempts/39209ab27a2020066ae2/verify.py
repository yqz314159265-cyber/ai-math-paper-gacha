#!/usr/bin/env python3
"""Exact integer checks for the N=6 Rudin-uniqueness witness."""

from math import gcd, isqrt


def square_root_if_square(x: int) -> int | None:
    r = isqrt(x)
    return r if r * r == x else None


def squares_in_progression(n: int, q: int, a: int) -> list[tuple[int, int, int]]:
    out = []
    for j in range(n):
        value = q * j + a
        root = square_root_if_square(value)
        if root is not None:
            out.append((j, value, root))
    return out


def main() -> None:
    for q, a in ((120, 49), (168, 121), (24, 1)):
        hits = squares_in_progression(6, q, a)
        print(f"q={q}, a={a}, gcd={gcd(q, a)}, square_hits={hits}")

    counts = {a: len(squares_in_progression(6, 24, a)) for a in range(1, 26)}
    print("Q(6;24,a) for 1<=a<=25:", counts)
    print("maximum in this finite range:", max(counts.values()))

    assert gcd(120, 49) == 1
    assert squares_in_progression(6, 120, 49) == [
        (0, 49, 7), (1, 169, 13), (2, 289, 17), (4, 529, 23)
    ]
    assert len(squares_in_progression(6, 24, 1)) == 4
    assert max(counts.values()) <= 4


if __name__ == "__main__":
    main()
