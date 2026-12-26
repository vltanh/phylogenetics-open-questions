"""Deterministic planted distances for sparse end-to-end reconstruction."""

from fractions import Fraction
from itertools import product
from math import ceil, log2
from time import perf_counter
import argparse

from placement import Backbone


def planted(spine, bits, perturb):
    """Use consecutive fragments as overlaps in each balanced group."""
    if spine < 2 or bits < 1:
        raise ValueError("Spine and group size must be at least two")
    edges = [(x, x + 1) for x in range(spine - 1)]
    edges += [(x, spine + x) for x in range(spine)]
    edges += [(0, 2 * spine), (spine - 1, 2 * spine + 1)]
    location = {leaf: 8 * x for x, leaf in edges if leaf >= spine}
    width = 1 << bits
    count = (spine - 1) * width
    calls = 0

    def distance(a, b):
        nonlocal calls
        calls += 1
        if isinstance(b, tuple):
            assert isinstance(a, tuple) and a[0] == b[0]
            true = 2 * (a[1] ^ b[1]).bit_length()
        elif isinstance(a, tuple):
            true = bits + 1 + 8 + abs(8 * a[0] + 3 - location[b])
        else:
            assert a != b
            true = 16 + abs(location[a] - location[b])
        if perturb:
            return true + Fraction((hash(a) ^ hash(b)) % 3 - 1, 32)
        return true

    start = perf_counter()
    model = Backbone(edges)
    fragments = product(range(spine - 1), range(width))
    overlaps = (((i, j), (i, j + 1)) for i, j in product(range(spine - 1), range(width - 1)))
    result = model.recover(fragments, overlaps, distance, gap=1 if perturb else 0)
    elapsed = perf_counter() - start
    assert len(result) == spine - 1
    assert calls <= count * (6 * ceil(log2(len(edges))) + 4)

    def verify(node, g, lo, size):
        assert node.depth == bits + 2 - size.bit_length()
        if size == 1:
            assert node.label == (g, lo) and not node.children
            return lo
        a, b = node.children
        assert a.depth == b.depth
        # Quotient color names do not determine child order.
        cursor = a
        while cursor.children:
            cursor = cursor.children[0]
        if cursor.label[1] >= lo + size // 2:
            a, b = b, a
        verify(a, g, lo, size // 2)
        verify(b, g, lo + size // 2, size // 2)

    for g in range(spine - 1):
        [(coordinate, tree, alternative)] = result[g, g + 1]
        assert alternative is None
        verify(tree, g, 0, width)
    print(f"{count} fragments, {calls} distance queries, perturbation={perturb}, {elapsed:.3f} s")


def all_edges():
    edges = [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (1, 6), (2, 7), (3, 8), (3, 9)]
    model = Backbone(edges)

    def distances(v, parent, base):
        values = {v: base}
        for i in model.graph[v]:
            if i != parent:
                values.update(distances(i, v, base + 8))
        return values

    matrix = {v: distances(v, None, 0) for v in model.graph}
    for u, v in edges:
        for offset in (1, 4, 7):
            matrix["f"] = distances(u, v, offset + 3) | distances(v, u, 11 - offset)
            edge, x, b = model.place("f", lambda i, j: matrix[i][j])
            assert edge == (u, v) and b == 3 and x == matrix[u][model.reference[v, u]] + offset
    for name, offset in zip("abc", (2, 6, 2)):
        matrix[name] = distances(1, 2, offset + 3) | distances(2, 1, 11 - offset)
    answer = model.recover("abc", [], lambda i, j: matrix[i][j])
    [(x, first, _), (y, second, _)] = answer[1, 2]
    assert y - x == 4 and second.label == "b" and {n.label for n in first.children} == {"a", "c"}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--spine", type=int, default=32)
    parser.add_argument("--bits", type=int, default=4)
    args = parser.parse_args()
    all_edges()
    planted(args.spine, args.bits, False)
    planted(args.spine, args.bits, True)
