"""Enumerate projective coordinates at small primes and test a finite union bound."""
from fractions import Fraction


def projective_vectors(p):
    """Unique triples whose first nonzero entry is 1."""
    yield from ((1, a, b) for a in range(p) for b in range(p))
    yield from ((0, 1, a) for a in range(p))
    yield (0, 0, 1)


def check_plane(p):
    vectors = list(projective_vectors(p))
    assert len(vectors) == p * p + p + 1
    counts = []
    for a, b, c in vectors:
        counts.append(sum((a * x + b * y + c * z) % p == 0 for x, y, z in vectors))
    assert min(counts) == max(counts) == p + 1
    return len(vectors), p + 1


def union_bound_certificate(bound):
    """Rational constants for the independent-sampling argument in REPORT.md."""
    lines = bound * bound + bound + 1
    empty = lines * Fraction(3, 8) ** 100
    overflow = lines * Fraction(600, 1001) ** 1001
    assert 2 * empty < 1 and 2 * overflow < 1 and empty + overflow < 1
    return empty + overflow


if __name__ == "__main__":
    for prime in (2, 3, 5, 7, 11, 17, 31):
        lines, line_size = check_plane(prime)
        print(f"p={prime}: {lines} lines; every line has {line_size} points")
    bound = 10**18
    union_bound_certificate(bound)
    print(f"At p <= {bound}, each of the two rational error bounds is < 1/2.")
