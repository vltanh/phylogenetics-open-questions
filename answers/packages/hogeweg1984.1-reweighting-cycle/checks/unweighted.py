"""Unweighted global alignment with all maximizing traceback choices."""
from fractions import Fraction
from functools import cache
from itertools import combinations

ROWS = (
    "3333741010100101010433333",
    "3333741010102222266433333",
    "2323222122022122222433333",
    "333371010101010101033333",
    "5555751550505551022555555",
)
OPEN = 5
LABELS = "ABCDE"
C_GUIDE = (((("A", "B"), "C"), "D"), "E")
D_GUIDE = (((("A", "B"), "D"), "C"), "E")
GAP = frozenset("-")


def guides(labels):
    if len(labels) == 1:
        yield labels[0]
        return
    for size in range(1, len(labels)):
        for rest in combinations(labels[1:], size-1):
            left = (labels[0],) + rest
            right = tuple(x for x in labels if x not in left)
            for a in guides(left):
                for b in guides(right):
                    yield a, b


def clades(t):
    if isinstance(t, str):
        return {frozenset(t)}
    a, b = map(clades, t)
    return a | b | {frozenset.union(*(a | b))}


def splits(t):
    return {x if len(x) == 2 else frozenset(LABELS)-x
            for x in clades(t) if len(x) in (2, 3)}


def leaf(i):
    return tuple(map(frozenset, ROWS[LABELS.index(i)]))


def steps(a, b):
    if a and b:
        yield 1, 1, int(bool(a[0] & b[0]))
    for k in range(1, len(a)+1):
        yield k, 0, -OPEN
    for k in range(1, len(b)+1):
        yield 0, k, -OPEN


@cache
def best(a, b):
    if not a and not b:
        return 0
    return max(cost + best(a[i:], b[j:]) for i, j, cost in steps(a, b))


def optimal(a, b):
    if not a and not b:
        yield (), ()
        return
    for i, j, cost in steps(a, b):
        if cost + best(a[i:], b[j:]) == best(a, b):
            for x, y in optimal(a[i:], b[j:]):
                yield (a[:i] if i else (GAP,)*j)+x, (b[:j] if j else (GAP,)*i)+y


@cache
def progress(tree):
    if isinstance(tree, str):
        return {(leaf(tree), None)}
    found = set()
    for a, i in progress(tree[0]):
        for b, j in progress(tree[1]):
            for x, y in optimal(a, b):
                assert len(x) == len(y) == 25
                g = i if i is not None else j
                if len(a) == 24 or len(b) == 24:
                    assert g is None
                    g = (x if len(a) == 24 else y).index(GAP)
                state = tuple((u & v) or (u | v) for u, v in zip(x, y))
                found.add((state, g))
    assert found
    return found


def similarity(i, j, gap):
    if gap is None:
        return best(leaf(i), leaf(j))
    def aligned(i):
        s = ROWS[LABELS.index(i)]
        return s[:gap]+"-"+s[gap:] if i == "D" else s
    return sum(a == b for a, b in zip(aligned(i), aligned(j))) - OPEN*("D" in (i, j))


@cache
def cluster(gap):
    def mean(a, b):
        return Fraction(sum(similarity(i, j, gap) for i in a for j in b), len(a)*len(b))
    forest = [(i, i) for i in LABELS]
    while len(forest) > 1:
        ranked = sorted(((mean(a[0], b[0]), a, b) for a, b in combinations(forest, 2)),
                        key=lambda row: row[0], reverse=True)
        value, a, b = ranked[0]
        if len(ranked) > 1:
            assert value - ranked[1][0] >= Fraction(1, 2)
        forest.remove(a)
        forest.remove(b)
        forest.append((a[0]+b[0], (a[1], b[1])))
    return forest[0][1]


def check():
    table = {
        None: [18, 9, 12, 6, 12, 11, 4, 5, 2, -1],
        19: [18, 9, 12, 6, 12, 5, 4, 5, 2, -2],
        5: [18, 9, 11, 6, 12, 11, 4, 2, 2, -1],
    }
    for g, row in table.items():
        assert [similarity(i, j, g) for i, j in combinations(LABELS, 2)] == row
    assert clades(cluster(None)) == clades(D_GUIDE)
    for g in range(25):
        assert clades(cluster(g)) == clades(D_GUIDE if g == 5 else C_GUIDE)
    assert {i for _, i in progress(D_GUIDE)} == {19}
    assert {i for _, i in progress(C_GUIDE)} == {5}
    assert splits(D_GUIDE) != splits(C_GUIDE)
    trees = list(guides(tuple(LABELS)))
    assert len(trees) == len({frozenset(clades(t)) for t in trees}) == 105
    by_split = {}
    gaps = set()
    for t in trees:
        for _, g in progress(t):
            assert g is not None and splits(t) != splits(cluster(g))
            gaps.add(g)
            by_split.setdefault(frozenset(splits(t)), set()).add(g)
    assert by_split[frozenset(splits(C_GUIDE))] == {5}
    assert by_split[frozenset(splits(D_GUIDE))] == {17, 18, 19}
    assert gaps == {5, 14, 15, 16, 17, 18, 19}
    print("Strict initialized cycle. No rooted guide reproduces its unrooted topology.")


if __name__ == "__main__":
    check()
