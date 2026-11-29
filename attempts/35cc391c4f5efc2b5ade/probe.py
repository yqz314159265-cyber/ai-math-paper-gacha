"""Exhaustively count monochromatic triangles in binary first-difference colorings."""

import argparse
import json
from itertools import combinations
from math import comb


def color(x, y):
    difference = x ^ y
    if not difference:
        raise ValueError("distinct endpoints required")
    return (difference & -difference).bit_length() - 1


def explore(bits):
    vertices = range(1 << bits)
    palette = [[0] * len(vertices) for _ in vertices]
    for a, b in combinations(vertices, 2):
        palette[a][b] = palette[b][a] = color(a, b)
    matches = sum(palette[a][b] == palette[b][c] == palette[c][a]
                  for a, b, c in combinations(vertices, 3))
    return {"bits": bits, "vertices": len(vertices), "triangles": comb(len(vertices), 3),
            "monochromatic_triangles": matches}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-bits", type=int, default=7, choices=range(1, 9))
    args = parser.parse_args()
    rows = [explore(bits) for bits in range(1, args.max_bits + 1)]
    print(json.dumps(rows, indent=2))
