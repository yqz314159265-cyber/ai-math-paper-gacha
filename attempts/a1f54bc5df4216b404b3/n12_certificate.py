#!/usr/bin/env python3
"""Exhaustively check the size-five irreducible covering set from divisors of 12."""

from __future__ import annotations

from itertools import combinations, product
from math import lcm


MODULI = (2, 3, 4, 6, 12)
WITNESS = {2: 0, 3: 1, 4: 3, 6: 5, 12: 9}


def covers(moduli: tuple[int, ...], residues: tuple[int, ...]) -> bool:
    """A periodic assignment covers Z iff it covers one full lcm period."""
    period = lcm(*moduli) if moduli else 1
    return all(any(x % m == r for m, r in zip(moduli, residues)) for x in range(period))


def main() -> None:
    full_period = lcm(*MODULI)
    assert full_period == 12
    assert covers(MODULI, tuple(WITNESS[m] for m in MODULI))

    proper_subsets = 0
    proper_assignments = 0
    for size in range(len(MODULI)):
        for subset in combinations(MODULI, size):
            proper_subsets += 1
            assignments = 0
            for residues in product(*(range(m) for m in subset)):
                assignments += 1
                proper_assignments += 1
                if covers(subset, residues):
                    raise AssertionError(
                        f"proper subset covers after fresh residue choice: {subset=} {residues=}"
                    )
            expected = 1
            for m in subset:
                expected *= m
            assert assignments == expected

    total_full_assignments = 1
    for m in MODULI:
        total_full_assignments *= m
    full_cover_count = sum(
        covers(MODULI, residues)
        for residues in product(*(range(m) for m in MODULI))
    )
    reciprocal_sum_numerator = sum(12 // m for m in MODULI)
    assert reciprocal_sum_numerator == 16

    print(f"moduli={MODULI}")
    print(f"period={full_period}")
    print(f"covering_residues={tuple(WITNESS[m] for m in MODULI)}")
    print(f"covered_residues_mod_12={tuple(x for x in range(12) if any(x % m == WITNESS[m] for m in MODULI))}")
    print(f"proper_subsets_checked={proper_subsets}")
    print(f"fresh_residue_assignments_checked_for_proper_subsets={proper_assignments}")
    print(f"covering_assignments_for_full_set={full_cover_count}/{total_full_assignments}")
    print(f"reciprocal_sum={reciprocal_sum_numerator}/12=4/3")
    print("PASS: the set covers Z and no proper subset covers for any residue assignment")


if __name__ == "__main__":
    main()
