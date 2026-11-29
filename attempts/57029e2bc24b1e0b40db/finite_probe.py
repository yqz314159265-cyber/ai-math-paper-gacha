"""Compare the clique method and the finite analogue on every labeled 5-vertex graph."""
from itertools import combinations


def analyze(edge_mask, edges, vertices):
    neighbors = [0] * vertices
    for i, (u, v) in enumerate(edges):
        if edge_mask >> i & 1:
            neighbors[u] |= 1 << v
            neighbors[v] |= 1 << u
    full = (1 << vertices) - 1
    independent = [True] * (full + 1)
    clique = [True] * (full + 1)
    chromatic = [0] * (full + 1)
    for subset in range(1, full + 1):
        first = subset & -subset
        rest = subset ^ first
        adj = neighbors[first.bit_length() - 1]
        independent[subset] = independent[rest] and not (adj & rest)
        clique[subset] = clique[rest] and adj & rest == rest
        best = subset.bit_count()
        color_class = subset
        while color_class:
            if independent[color_class]:
                best = min(best, 1 + chromatic[subset ^ color_class])
            color_class = (color_class - 1) & subset
        chromatic[subset] = best
    maximum_clique = max(s.bit_count() for s in range(full + 1) if clique[s])
    return chromatic[full], maximum_clique, set(chromatic)


def main():
    vertices = 5
    edges = list(combinations(range(vertices), 2))
    graph_count = 1 << len(edges)
    gaps = []
    for graph in range(graph_count):
        colors, clique, realized = analyze(graph, edges, vertices)
        assert realized == set(range(colors + 1))
        if colors > clique:
            gaps.append((colors, clique))
    assert gaps == [(3, 2)] * 12
    print(f"{graph_count} graphs realize every intermediate finite color count")
    print(f"{len(gaps)} graphs have chromatic number 3 and maximum clique size 2")


if __name__ == "__main__":
    main()
