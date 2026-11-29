#!/usr/bin/env python3
"""Exact replay for the A086766 conjecture 2 counterexample n=104040."""
N = 104_040
MODULUS = 999_999


def candidate(r: int) -> int:
    assert r >= 1
    rep = N * sum(10 ** (6 * i) for i in range(r))
    return 10 * rep + 1


def main() -> None:
    assert N == 2**3 * 3**2 * 5 * 17**2
    assert 999_999 == 10**6 - 1
    assert 10 * N == 1_040_400
    assert 1_020**2 == 1_040_400
    assert 201**2 == 40_401

    for r in range(1, 301):
        # T = 10^(3r); L and R are the factors in the exact identity.
        t = 10 ** (3 * r)
        left = 1_020 * t - 201
        right = 1_020 * t + 201
        p = candidate(r)

        assert MODULUS * p == left * right
        assert 0 < left < right < p

        # Independent check of the lower-bound inequality used for every r:
        # u = 10^(3(r-1)) >= 1, t = 1000*u, and the last term of the
        # geometric sum gives p >= 1_040_400*u^2 + 1.
        u = 10 ** (3 * (r - 1))
        assert t == 1_000 * u
        assert p >= 1_040_400 * u * u + 1
        assert 1_040_400 * u * u + 1 > 1_020_000 * u + 201 == right

    print("PASS: n=104040 is positive and has prime factors 3 and 17, so it is not 10^m.")
    print("PASS: exact product identity and 0 < L < R < p for r=1..300.")
    print("PASS: all 300 candidates are composite; the accompanying inequalities establish this for every r>=1.")


if __name__ == "__main__":
    main()
