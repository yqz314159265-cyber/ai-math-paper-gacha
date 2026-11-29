#!/usr/bin/env python3
"""Exact least-factor log-excess bounds on selected prime-index windows.

This uses only Python's standard library and the existing prime-power census
rows. It classifies the sign of sum_p (2 log P^-(F_p) - log F_p) on each
window by comparing integer products; it does not extrapolate past the tested
windows.
"""
from __future__ import annotations

import sys
sys.dont_write_bytecode = True

from collections import Counter
from math import isqrt, prod

import check_prime_power_census as census


def prime_windows() -> list[tuple[int, int]]:
    # The power-of-two windows are pairwise disjoint. The final 2361 test is
    # a separately labelled extra window and intentionally overlaps (2048,4096].
    return [(n, 2 * n) for n in
            (8, 16, 32, 64, 128, 256, 512, 1024, 2048)] + [(2361, 4722)]


def log2_ratio_bracket(a: int, b: int) -> str:
    """Return strict integer bounds for log2(a/b), without floating point."""
    lo = a.bit_length() - 1 - b.bit_length()
    hi = a.bit_length() - (b.bit_length() - 1)
    return f"({lo}, {hi})"


def main() -> None:
    fib = census.fibonacci_table(4723)
    rows = census.read_old_rows() + census.read_extension_rows()
    positives = set(census.positive_indices())
    negative_by_index: dict[int, dict[str, int | str]] = {}
    categories: Counter[str] = Counter()
    for row in rows:
        p = int(row["p"])
        categories[census.verify_row(row, fib)] += 1
        negative_by_index[p] = row

    tested: set[int] = set()
    print("window | prime indices | classification | log2(lower/total) | log2(upper/total)")
    for i, (left, right) in enumerate(prime_windows()):
        indices = [p for p in range(left + 1, right + 1) if census.is_prime(p)]
        if i < 9 and tested.intersection(indices):
            raise ValueError("Requested windows are not disjoint")
        tested.update(indices)

        lower_factors: list[int] = []
        upper_factors: list[int] = []
        total_factors: list[int] = []
        for p in indices:
            value = fib[p]
            total_factors.append(value)
            if p in positives:
                # Accepted positive indices are backed by the repository's
                # named Lean prime-value certificates.
                lower_factors.append(value * value)
                upper_factors.append(value * value)
                continue

            row = negative_by_index.get(p)
            if row is None:
                raise ValueError(f"Prime index {p} is missing from both census lists")
            if value <= 1:
                raise ValueError(f"Unexpected unit value in tested window at index {p}")

            # P^-(F_p) >= 2 and P^-(F_p) <= floor(sqrt(F_p)).
            # Any verified proper split gives an additional upper bound by
            # each of its two factors.
            candidates = [isqrt(value)]
            kind = str(row["kind"])
            if kind == "divisor":
                d = int(row["d"])
                candidates.extend((d, value // d))
            elif kind == "fermat":
                g = int(row.get("actual_g", row.get("g", 1)))
                if 1 < g < value:
                    candidates.extend((g, value // g))
            elif kind != "unit":
                raise ValueError(f"Unexpected census row kind {kind!r} at index {p}")

            lower_factors.append(2 * 2)
            upper_factors.append(min(candidates) ** 2)

        lower = prod(lower_factors)
        upper = prod(upper_factors)
        total = prod(total_factors)
        if lower > total:
            classification = "positive certified"
        elif upper <= total:
            classification = "nonpositive certified"
        else:
            classification = "undetermined"

        if not (lower <= upper):
            raise AssertionError("Least-factor product bounds are inconsistent")
        label = f"({left},{right}]" + (" (extra overlap test)" if i == 9 else "")
        print(f"{label} | {len(indices)} | {classification} | "
              f"{log2_ratio_bracket(lower, total)} | {log2_ratio_bracket(upper, total)}")

    print(f"Rows reused: {len(rows)}; verified split categories: {dict(sorted(categories.items()))}")
    print(f"Prime indices tested: {len(tested)}; accepted prime-value indices in windows: "
          f"{len(tested & positives)}; maximum tested index: {max(tested, default=0)}")


if __name__ == "__main__":
    main()
