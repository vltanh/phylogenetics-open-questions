"""Exact topology, inequality and fixed-size checks for rooted triplet fit."""

import re
from collections import Counter
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from verify_nonbinary import clusters, trees, triplets

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean" / "TripletStar"
A = ((1, (0, 3)), (4, (2, 5)))
B = ((((1, 3), 5), 2), (0, 4))
C = (((1, ((0, 4), 5)), 2), 3)
D = ((0, 5), ((1, 3), (2, 4)))
E = (((0, (1, 2)), 4), (3, 5))
W = ((1, 3), ((0, 4), (2, 5)))
VOTERS = A, B, C, D, E
Q = (0, 2, 1)


def is_binary(tree):
    return isinstance(tree, int) or (len(tree) == 2 and all(map(is_binary, tree)))


def clades(tree):
    return frozenset(clusters(tree)[1])


def triples(n):
    return [
        (a, b, c)
        for a, b in combinations(range(n), 2)
        for c in range(n)
        if c not in (a, b)
    ]


def source(name):
    return (LEAN / (name + ".lean")).read_text()


def read_table(name):
    body = source(name)
    return {
        int(k): list(map(int, v.split(",")))
        for k, v in re.findall(r"\| (\d+) => \[([\s,\d]+)\]", body)
    }


def read_tree(name, tree):
    body = source(name).split("def " + tree + " : Tree :=", 1)[1].split("\n", 1)
    tokens = iter(
        re.findall(
            r"\.fork|\d+",
            (body[0] + ("\n" + body[1] if len(body) > 1 else "")).split("\ndef ", 1)[0],
        )
    )

    def parse():
        head = next(tokens)
        if head == ".fork":
            return parse(), parse()
        return int(head)

    return parse()


def check_codes():
    order = [(1, 2, 0), (0, 2, 1), (0, 1, 2)] + [q for q in triples(5) if max(q) > 2]
    assert len(order) == len(set(order)) == 30
    cover = read_table("FiveDefs")
    for mask in range(32):
        labels = tuple(i for i in range(5) if mask >> i & 1)
        states = (
            {0}
            if not labels
            else {
                sum(32**j for j, q in enumerate(order) if q in triplets(t))
                for t in trees(labels)
                if is_binary(t)
            }
        )
        assert sorted(states) == cover[mask]


def small_profiles():
    """Use all leaf names and voter orders up to a permutation of voters."""
    for n in (3, 4, 5):
        universe = tuple(t for t in trees(tuple(range(n))) if is_binary(t))
        codes = tuple(
            sum(1 << j for j, q in enumerate(triples(n)) if q in triplets(t))
            for t in universe
        )
        assert len(codes) == len(set(codes))
        score = tuple(tuple((a & b).bit_count() for b in codes) for a in codes)
        for i, j, k in combinations_with_replacement(range(len(codes)), 3):
            x, y, z = score[i], score[j], score[k]
            high = max(x[i] + y[i] + z[i], x[j] + y[j] + z[j], x[k] + y[k] + z[k])
            voted = codes[i] | codes[j] | codes[k]
            for code, s, t, r in zip(codes, x, y, z):
                if s + t + r > high:
                    assert not code & ~voted
    p = (((0, 1), (2, (3, 4))), ((((0, 1), 4), 2), 3), (((0, 3), 4), (1, 2)))
    tied = (((0, 1), (3, 4)), 2)
    for name, t in zip("ABCW", p + (tied,)):
        assert read_tree("TiedDefs", "tie" + name) == t

    def score(t):
        return sum(len(triplets(t) & triplets(u)) for u in p)

    assert [score(t) for t in p + (tied,)] == [15, 15, 14, 15]
    assert max(map(score, trees(tuple(range(5))))) == 15
    assert (1, 3, 2) in triplets(tied) - set.union(*(triplets(u) for u in p))


def budgets():
    table = read_table("WeightedDefs")
    for index in range(1, 10):
        voters = (
            [t for j, t in enumerate(VOTERS[:3]) if index >> j & 1]
            if index <= 7
            else VOTERS[: index - 4]
        )
        votes = Counter(q for t in voters for q in triplets(t))

        def cut(a, b, votes=votes):
            return sum(
                v
                for (x, y, z), v in votes.items()
                if (a >> x & a >> y & b >> z & 1) or (b >> x & b >> y & a >> z & 1)
            )

        opt = [0] * 64
        for s in range(1, 64):
            for a in range(1, s):
                if a & s == a:
                    opt[s] = max(opt[s], opt[a] + opt[s ^ a] + cut(a, s ^ a))
        assert table[index] == opt
        if index >= 7:
            target = {10, 17, 36, 53, 63}
            allowed = target | {0, 1, 2, 4, 8, 16, 32}
            for s in sorted(allowed):
                for a in range(s + 1):
                    if a & s != a:
                        continue
                    b = s ^ a
                    if opt[a] + opt[b] + cut(a, b) + (index == 7) >= opt[s]:
                        assert a in allowed and b in allowed
                        for f in target:
                            if f != s and f & s == f:
                                assert f & a == f or f & b == f


def classify():
    for name, t in zip(
        ("treeA", "treeB", "treeC", "treeD", "treeE", "center"), VOTERS + (W,)
    ):
        assert read_tree("WeightedDefs", name) == t
    assert len(set(map(clades, VOTERS + (W,)))) == 6
    assert all(Q not in triplets(t) and len(triplets(t)) == 20 for t in VOTERS)
    assert triplets(W) - set.union(*(triplets(t) for t in VOTERS[:3])) == {Q}
    expected = clades(W)
    panel = [triplets(t) for t in VOTERS]
    universe = trees(tuple(range(6)))
    points = [tuple(len(triplets(t) & v) for v in panel) for t in universe]
    assert points[
        universe.index(next(t for t in universe if clades(t) == expected))
    ] == (11, 10, 11, 8, 4)
    others = [p for p, t in zip(points, universe) if clades(t) != expected]
    assert len(others) == len(universe) - 1
    assert max(sum(max(0, c - 5) for c in p[:3]) for p in others) == 15
    for j, s, d in [(3, 32, 2), (4, 40, 1), (5, 44, 1)]:
        assert max(sum(p[:j]) for p in others) == s - d
    forced = [
        frozenset({1, 3}),
        frozenset({0, 4}),
        frozenset({2, 5}),
        frozenset({0, 2, 4, 5}),
    ]
    for j, loss in [
        (3, [25, 28, 28, 22]),
        (4, [29, 36, 36, 26]),
        (5, [33, 39, 40, 28]),
    ]:
        assert [
            sum(
                points[
                    next(
                        i for i, t in enumerate(universe) if clades(t) == expected - {f}
                    )
                ][:j]
            )
            for f in forced
        ] == loss

    # A clipping inequality proves the weighted bound for every multiplicity.
    # The grid exercises ties, zero weights, sparse profiles and the sharp margin.
    vectors = {p[:3] for p in others}
    assert all(
        (20 if i == j else 5) == len(panel[i] & panel[j])
        for i in range(3)
        for j in range(3)
    )
    for n in range(3, 20):
        best = -1000
        for a in range(n + 1):
            for b in range(n - a + 1):
                c = n - a - b
                s = 11 * a + 10 * b + 11 * c
                v = 5 * n + 15 * max(a, b, c)
                assert max(a * x + b * y + c * z for x, y, z in vectors) == v
                assert (s > v) == (
                    9 * a < 5 * b + 6 * c
                    and 10 * b < 6 * a + 6 * c
                    and 9 * c < 6 * a + 5 * b
                )
                if s > v:
                    assert a * b * c > 0
                best = max(best, s - v)
        assert best == 5 * n - 13 * ((n + 2) // 3)
        assert (best > 0) == (n in (3, 6, 8, 9, 11, 12) or n >= 14)
    assert 11 * 2 + 10 * 3 + 11 * 3 == 85 == 5 * 8 + 15 * 3
    for n in range(3, 82):
        k, r = divmod(n - 3, 3)
        s = (32, 40, 44)[r] + 32 * k
        gap = (2, 1, 1)[r] + 2 * k
        assert max(sum(p[: 3 + r]) + k * sum(p[:3]) for p in others) <= s - gap


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check_codes()
    small_profiles()
    budgets()
    classify()
    print(
        "PASS small profiles, weighted optima, triplet counts, contractions and margins"
    )


if __name__ == "__main__":
    main()
