"""Check the witness using undirected paths, complete splits and integer cut tests."""
from fractions import Fraction
from itertools import combinations, product

from verify import connected, path_edges

A = tuple(range(4))
B = (4, 5)
X = A + B
V = set(range(17))
LEAVES = tuple(i + 11 for i in X)
CHILDREN = ((1, 2), (3, 4), (12, 7), (11, 5), (14, 6), (13, 7),
            (9, 10), (8,), (9, 10), (15,), (16,))
HYBRIDS = (7, 9, 10)
ARCS = {(a, b) for a, children in enumerate(CHILDREN) for b in children}
LENGTHS = ((0, 6, 6, 2, 6, 10, 5, 0, 5, 0, 0, 1, 2, 2, 2, 2, 2),
           (0, 6, 6, 2, 6, 10, 5, 1, 4, 1, 1, 1, 2, 2, 2, 1, 1))
TABLE = ((0, 17, 13, 11, 18, 18),
         (17, 0, 28, 22, 24, 24),
         (13, 28, 0, 22, 24, 24),
         (11, 22, 22, 0, 18, 18),
         (18, 24, 24, 18, 0, 18),
         (18, 24, 24, 18, 18, 0))


def structure():
    assert all(a < b for a, b in ARCS)
    assert {(a, b) for a, b in ARCS if b in HYBRIDS} == {
        (5, 7), (2, 7), (6, 9), (8, 9), (6, 10), (8, 10)}
    for v in V:
        inc = sum(b == v for _, b in ARCS)
        out = sum(a == v for a, _ in ARCS)
        expected = ((0, 2) if v == 0 else (1, 0) if v in LEAVES
                    else (2, 1) if v in HYBRIDS else (1, 2))
        assert (inc, out) == expected
    for v in V - {0}:
        assert LENGTHS[0][v] > 0 or v in HYBRIDS and LENGTHS[0][v] == 0
        assert LENGTHS[1][v] > 0
    vs = V - set(LEAVES)
    core = {(a, b) for a, b in ARCS if b in vs}
    assert len(core) - len(vs) + 1 == 3
    assert all(connected(vs, core - {e}) for e in core)
    assert {(0, 1), (1, 3), (3, 11), (0, 2), (2, 12)} <= ARCS


def switching_tables():
    fixed = {(a, b) for a, b in ARCS if b not in HYBRIDS}
    options = [[(u, v) for u, w in ARCS if w == v] for v in HYBRIDS]
    for picks in product(*options):
        tree = fixed | set(picks)
        assert connected(V, tree) and len(tree) + 1 == len(V)
        matrices = []
        for lengths in LENGTHS:
            matrix = tuple(tuple(sum(lengths[b] for a, b in path_edges(
                tree, LEAVES[i], LEAVES[j])) for j in X) for i in X)
            matrices.append(matrix)
        assert matrices[0] == matrices[1]
        yield matrices[0]


def score(d):
    left = 2 * (d[1][2] + d[1][3] + d[2][3] + d[4][5]) + d[0][4] + d[0][5]
    right = 2 * sum(d[0][i] for i in A[1:]) + sum(d[i][j] for i in A[1:] for j in B)
    return left, right


def compatible(s, t):
    return not (s & t and s - t and t - s and set(X) - (s | t))


def quartet(d, x, y, z, w):
    return d[x][y] + d[z][w], d[x][z] + d[y][w], d[x][w] + d[y][z]


def split_test(d):
    target = frozenset(A)
    margins = []
    for x, y in combinations(A, 2):
        lo, hi, alt = quartet(d, x, y, *B)
        assert lo < hi == alt
        margins.append(int(hi - lo))
    passing = []
    for bits in product((0, 1), repeat=5):
        s = frozenset({0} | {i for i, bit in enumerate(bits, start=1) if bit})
        t = set(X) - s
        if not t:
            continue
        cut = [[int((i in s) != (j in s)) for i in X] for j in X]
        if compatible(s, target):
            left, right = score(cut)
            assert left <= right
        if all(u <= v == w for a, b in combinations(s, 2) for c, e in combinations(t, 2)
               for u, v, w in [quartet(d, a, b, c, e)]):
            passing.append(s)
    retained = [s for s in passing if all(compatible(s, t) for t in passing)]
    assert target in retained
    return margins, sorted("".join("abcdef"[i] for i in sorted(s))
                           for s in retained if 1 < len(s) < 5)


def check():
    structure()
    switches = tuple(switching_tables())
    assert len(switches) == 8
    d = tuple(tuple(Fraction(sum(m[i][j] for m in switches), len(switches))
                    for j in X) for i in X)
    assert d == TABLE
    assert score(d) == (216, 214)
    margins, splits = split_test(d)
    assert min(margins) == 2
    return {"distance": TABLE, "strict_margins": margins,
            "retained_internal_shores_containing_a": splits, "score": (216, 214)}


if __name__ == "__main__":
    print(check())
