#!/usr/bin/env python3
"""Replay every negative certificate between Fibonacci indices 2972 and 4722."""
from __future__ import annotations

from math import isqrt
from pathlib import Path
import re

GROUP = re.compile(r"^def fib4722NegativeBlock\d+ : List \(ℕ × ℕ\) :=\s*\[(.*?)\]", re.M | re.S)
ROW = re.compile(r"\((\d+),\s*(\d+)\)")
EXPECTED_GROUPS = [f"Group{i:02}.lean" for i in range(16)]


def main() -> None:
    group_dir = Path(__file__).parent / "Gacha" / "Negative4722"
    group_files = sorted(group_dir.glob("Group*.lean"))
    if [path.name for path in group_files] != EXPECTED_GROUPS:
        raise ValueError("Expected all 16 group files, Group00.lean through Group15.lean")

    entries = []
    for path in group_files:
        blocks = GROUP.findall(path.read_text(encoding="utf-8"))
        if len(blocks) != 1:
            raise ValueError(f"Expected one negative block in {path.name}")
        entries.extend((int(p), int(d)) for p, d in ROW.findall(blocks[0]))

    primes = [p for p in range(2972, 4723) if all(p % d for d in range(2, isqrt(p) + 1))]
    if [p for p, _ in entries] != primes:
        raise ValueError("The certified rows must contain each prime index once and in order")

    rows = dict(entries)
    a, b = 0, 1
    divisors = fermat = 0
    for n in range(4723):
        if n in rows:
            d = rows[n]
            if d:
                if not 1 < d < a or a % d:
                    raise ValueError(f"Invalid factor at index {n}")
                divisors += 1
            else:
                if a % 2 == 0 or pow(2, a - 1, a) == 1:
                    raise ValueError(f"Invalid Fermat rejection at index {n}")
                fermat += 1
        a, b = b, a + b

    print(f"{len(entries)} prime indices in [2972, 4722]: "
          f"{divisors} proper divisors, {fermat} base-two rejections.")


if __name__ == "__main__":
    main()
