"""Independent full-tree scoring for both algorithms, and exhaustive graph checks."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

import anchored
import bags


def path_score(tree, rows):
    """Check quartet agreements with the four-point distance condition."""
    paths = {}
    def dfs(v, path):
        if isinstance(v, tuple):
            dfs(v[0], path + '0')
            dfs(v[1], path + '1')
        elif v is not None:
            paths[v] = path
    dfs(tree, '')
    def distance(a, b):
        a, b = paths[a], paths[b]
        i = 0
        while i < min(len(a), len(b)) and a[i] == b[i]:
            i += 1
        return len(a) + len(b) - 2*i
    return sum(w for a, b, c, d, w in rows if
               distance(a, b) + distance(c, d) < distance(a, c) + distance(b, d))


def quartet_rows(votes, x, y):
    result = []
    for a, b, k in votes:
        if k == -1:
            result.append((x, a, b, y, 1))
        elif k == 1:
            result.append((x, b, a, y, 1))
        else:
            result.append((x, y, a, b, 1))
    return result


def sparsity(votes):
    assert len({frozenset((x, y)) for x, y, _ in votes}) == len(votes)


def check_anchored():
    labels, x, y = range(4), 4, 5
    pairs = list(combinations(labels, 2))
    trees = bags.topologies(range(6))
    assert len(trees) == 105
    displayed = []
    for t in trees:
        displayed.append(tuple(next(k for k in (-1, 0, 1)
                                    if path_score(t, quartet_rows([(a, b, k)], x, y)))
                               for a, b in pairs))
    # Enumerating all binary trees, independently of the ordering DP, finds precisely
    # the same quartet signatures as all weak orders of the nonanchor labels.
    ranks = {tuple((r[a] > r[b]) - (r[a] < r[b]) for a, b in pairs)
             for r in product(range(4), repeat=4)}
    assert len(ranks) == 75 and set(displayed) == ranks
    for kinds in product((-1, 0, 1), repeat=len(pairs)):
        rows = [(a, b, k) for (a, b), k in zip(pairs, kinds)]
        assert anchored.optimum(rows)[0] == max(sum(a == b for a, b in zip(kinds, sig))
                                                   for sig in displayed)
    print("All 729 complete requests on four nonanchors checked against 105 full trees.")


def check_reduction():
    vertices = range(4)
    possible = list(combinations(vertices, 2))
    for bits in range(1 << len(possible)):
        edges = [e for i, e in enumerate(possible) if bits & (1 << i)]
        cover = min(s.bit_count() for s in range(16)
                    if all((s >> a) & 1 or (s >> b) & 1 for a, b in edges))
        rows, _ = anchored.cover_instance(vertices, edges, 0)
        assert anchored.optimum(rows)[0] == len(rows) - cover
        sparsity(rows)
    target = Fraction(2, 3)
    block, s = anchored.find_block(target)
    assert (len(block), s) == (6, 3)
    base = [(0, 1, -1), (1, 2, -1), (2, 0, -1)]
    for cutoff in range(4):
        rows = anchored.fixed_fraction(base, cutoff, target, block, s)
        sparsity(rows)
        new_score, _ = anchored.optimum(rows)
        assert (new_score >= target * len(rows)) == (cutoff <= 2)
    print("All 64 four-vertex cover gadgets and all cutoffs of a directed cycle passed.")


def check_bags():
    rng = Random(12013)
    # Includes empty through five-leaf intersections and siblings.
    cases = [
        [(None, [0, 1, 2, 3]), (0, [4, 5, 6, 7])],
        [(None, [0, 1, 2, 3]), (0, [3, 4, 5, 6])],
        [(None, [0, 1, 2, 3]), (0, [2, 3, 4, 5]), (0, [0, 1, 6])],
        [(None, [0, 1, 2, 3, 4]), (0, [1, 2, 3, 5]), (0, [0, 1, 2, 6])],
        [(None, [0, 1, 2, 3, 4]), (0, [1, 2, 3, 4, 5]), (1, [2, 3, 4, 5, 6])],
        [(None, [0, 1, 2, 3, 4, 5]), (0, [1, 2, 3, 4, 5, 6])],
    ]
    for decomp in cases:
        taxa = set().union(*(b for _, b in decomp))
        fours = sorted({f for _, b in decomp for f in combinations(sorted(b), 4)})
        # Precompute the independent scoring matrix once per decomposition.
        options = [(f[0], f[q], *(v for v in f[1:] if v != f[q]), 1)
                   for f in fours for q in (1, 2, 3)]
        matrix = [tuple(path_score(t, [row]) for row in options) for t in bags.topologies(taxa)]
        for _ in range(4):
            weights = [rng.randrange(-2, 6) for _ in options]
            rows = [(*row[:4], w) for row, w in zip(options, weights)]
            want = max(sum(a*b for a, b in zip(weights, flags)) for flags in matrix)
            got, witness = bags.solve(decomp, rows)
            assert path_score(witness, rows) == got == want
    print("24 signed-weight decomposition optima and witnesses checked against all trees.")


if __name__ == '__main__':
    check_anchored()
    check_reduction()
    check_bags()
