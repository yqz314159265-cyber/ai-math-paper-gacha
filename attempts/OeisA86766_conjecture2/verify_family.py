#!/usr/bin/env python3
"""Reproducible small-parameter checks for the OEIS A086766 family.
Uses only Python's standard library; no primality claims are made.
"""
from csv import writer
from math import gcd
import sys



def row(j: int, r: int):
    assert j >= 1 and r >= 1
    S = sum(100**i for i in range(j))
    T = 10 * 100**j
    A = 1010*S + 10
    B = 200*S + 1
    n = 10*(101*S + 1)**2
    geom = sum((T*T)**i for i in range(r))
    candidate = A*A*geom + 1
    left = A*T**r - B
    right = A*T**r + B
    assert T == 990*S + 10
    assert A*A + 1 == B*B + T*T
    assert (T*T - 1)*candidate == left*right
    assert 1 < left < candidate and 1 < right < candidate
    divisor = gcd(candidate, left)
    assert 1 < divisor < candidate and candidate % divisor == 0
    assert candidate == int(str(n) * r + "1")
    assert 10**(4*j+1) < n < 10**(4*j+2)
    assert len(str(n)) == 4*j+2
    assert not any(n == 10**m for m in range(4*j+3))
    return n, candidate, left, right, divisor

def main():
    csv = writer(sys.stdout, lineterminator="\n")
    csv.writerow(["j", "r", "n", "digits", "candidate", "scaled_left", "scaled_right",
                  "proper_divisor", "complementary_factor"])
    for j in range(1, 9):
        for r in range(1, 9):
            n, candidate, left, right, divisor = row(j, r)
            csv.writerow([j, r, n, len(str(n)), candidate, left, right,
                          divisor, candidate // divisor])


if __name__ == "__main__":
    main()
