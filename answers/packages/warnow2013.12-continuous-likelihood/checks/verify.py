"""Finite exact checks for short quartet witnesses and row rounding."""
from fractions import Fraction
from itertools import combinations
from math import ceil

Q = Fraction


def add_leaf(tree, leaf):
    for a, b in tree:
        node = -leaf
        yield [(x, y) for x, y in tree if (x, y) != (a, b)] + [(a, node), (b, node), (node, leaf)]


def graph(tree):
    links = {}
    for a, b in tree:
        links.setdefault(a, []).append(b)
        links.setdefault(b, []).append(a)
    return links


def nearest(links, start, exclude):
    frontier = [(start, exclude)]
    while True:
        leaves = [v for v, _ in frontier if v > 0]
        if leaves:
            return min(leaves)
        frontier = [(child, v) for v, prev in frontier for child in links[v] if child != prev]


def witnesses(tree):
    links = graph(tree)
    for a, b in tree:
        if a < 0 and b < 0:
            left = [nearest(links, x, a) for x in links[a] if x != b]
            right = [nearest(links, x, b) for x in links[b] if x != a]
            yield tuple(sorted(left + right)), min(tuple(sorted(left)), tuple(sorted(right)))


def distances(tree):
    links = graph(tree)
    n = max(links)
    out = {}
    for a in range(1, n + 1):
        stack = [(a, None, 0)]
        while stack:
            b, prev, length = stack.pop()
            if b > 0 and a < b:
                out[a, b] = length
            stack.extend((c, b, length + 1) for c in links[b] if c != prev)
    return out


def quartet_table(d, n):
    out = {}
    for a, b, c, e in combinations(range(1, n + 1), 4):
        options = [(d[a, b] + d[c, e], (a, b)),
                   (d[a, c] + d[b, e], (a, c)),
                   (d[a, e] + d[b, c], (a, e))]
        out[a, b, c, e] = min(options)[1]
    return out


trees = [[(1, -3), (2, -3), (3, -3)]]
checked_trees = 0
for n in range(4, 8):
    trees = [tree for old in trees for tree in add_leaf(old, n)]
    all_d = [distances(t) for t in trees]
    all_tables = [quartet_table(d, n) for d in all_d]
    for j, t in enumerate(trees):
        witness = list(witnesses(t))
        assert len(witness) == n - 3
        # The paper's H = 2 ceil(log2(n)) + 3.
        H = 2 * (n - 1).bit_length() + 3
        assert all(all_d[j][p] <= H for q, _ in witness for p in combinations(q, 2))
        matches = [i for i, table in enumerate(all_tables)
                   if all(table[q] == label for q, label in witness)]
        assert matches == [j]
        checked_trees += 1


def round_row(row, m):
    integers = [ceil(m * x) for x in row]
    total = sum(integers)
    return tuple(Q(x, total) for x in integers)


checked_rows = 0
for a, b, c in combinations(range(23), 3):
    row = Q(a, 20), Q(b-a-1, 20), Q(c-b-1, 20), Q(22-c, 20)
    assert sum(row) == 1
    for m in (3, 7, 13, 29):
        grid = round_row(row, m)
        assert sum(grid) == 1
        assert all(p <= (1 + Q(len(row), m)) * q for p, q in zip(row, grid))
        checked_rows += 1

print(f"Verified {checked_trees} definitive short witness systems and {checked_rows} rounding inequalities.")
