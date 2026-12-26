"""Exact distance checks on rooted unordered shapes, with an independent label optimizer."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb


@cache
def shapes(n, binary):
    if n == 1:
        return ((),)
    forest = []

    def extend(left, last, children):
        if left == 0:
            if len(children) >= 2 and (not binary or len(children) == 2):
                forest.append(tuple(sorted(children)))
            return
        if binary and len(children) >= 2:
            return
        for size in range(last, min(left, n - 1) + 1):
            for child in shapes(size, binary):
                if size == last and children and child < children[-1]:
                    continue
                extend(left - size, size, children + [child])
    extend(n, 1, [])
    return tuple(forest)


@cache
def cat(n):
    return () if n == 1 else ((), cat(n - 1))


@cache
def perfect(h):
    return (perfect(h - 1),) * 2 if h else ()


@cache
def histogram(t):
    if not t:
        return Counter()
    a, b = t
    return Counter([t]) + histogram(a) + histogram(b)


@cache
def info(t):
    if not t:
        return 1, 0, 0
    infos = list(map(info, t))
    return sum(n for n, _, _ in infos), 1 + sum(i for _, i, _ in infos), 1 + max(h for _, _, h in infos)


def cluster_masks(t):
    masks = set()
    top = 0

    def visit(u):
        nonlocal top
        if not u:
            top += 1
            return 1 << (top - 1)
        mask = sum(visit(v) for v in u)
        masks.add(mask)
        return mask

    masks.discard(visit(t))
    return masks


@cache
def caterpillar_labellings(n):
    refs = set()
    for order in permutations(range(n)):
        prefix = 0
        clusters = []
        for i, label in enumerate(order, 1):
            prefix += 1 << label
            if 2 <= i < n:
                clusters.append(prefix)
        refs.add(frozenset(clusters))
    return refs


@cache
def triplet(t):
    a = sorted((info(c)[0] for c in t), reverse=True)
    pairs = sum(i * comb(j, 2) for i, j in combinations(a, 2))
    fans = sum(i * j * k for i, j, k in combinations(a, 3))
    return sum(triplet(c) for c in t) + pairs + fans


def direct_triplets(t):
    n = info(t)[0]
    clades = sorted(cluster_masks(t), key=int.bit_count)
    triples = {}
    for trio in combinations(range(n), 3):
        masks = {i: 1 << i for i in trio}
        out = None
        for clade in clades:
            inside = [i for i in trio if clade & masks[i]]
            if len(inside) == 2:
                out = next(i for i in trio if i not in inside)
                break
        triples[trio] = out
    best = 0
    for seq in permutations(range(n)):
        pos = {label: i for i, label in enumerate(seq)}
        agreed = sum(out is not None and max(trio, key=pos.get) == out
                     for trio, out in triples.items())
        best = max(best, agreed)
    return len(triples) - best


def check():
    for n in range(1, 17):
        c = histogram(cat(n))
        for t in shapes(n, True):
            v = histogram(t)
            d1 = sum(abs(v[k] - c[k]) for k in v.keys() | c.keys())
            d2 = sum((v[k] - c[k]) ** 2 for k in v.keys() | c.keys())
            m = max(j for j in range(1, n + 1) if j == 1 or v[cat(j)])
            assert d1 == 2 * (n - m)
            assert 3 * sum(a * a for a in v.values()) <= n * n - 1
            assert (2 * triplet(t) == comb(n, 3)) == (t == perfect(n.bit_length() - 1))
            assert 2 * triplet(t) <= comb(n, 3)
            if n >= 2:
                assert 3 * d2 <= n * n - 4
                assert (3 * d2 == n * n - 4) == (t == perfect(n.bit_length() - 1))
        if n == 8:
            assert sum(1 for t in shapes(8, True) if cat(3) not in histogram(t)) > 1
    for n in range(2, 13):
        values = []
        for t in shapes(n, False):
            _, i, h = info(t)
            d = i + n - 1 - 2 * h
            values.append(d)
            assert (triplet(t) == comb(n, 3)) == (t == ((),) * n)
            assert (triplet(t) == 0) == (t == cat(n))
            if n <= 6:
                assert direct_triplets(t) == triplet(t)
            if n <= 7:
                clusters = cluster_masks(t)
                assert d == min(len(clusters ^ x) for x in caterpillar_labellings(n))
        jmax = (n - 1).bit_length()
        expected = 2 * n - 2 - min(2 * j + max(0, -(-n // (1 << (j - 1))) - 2)
                                   for j in range(1, jmax + 1))
        assert max(values) == expected
    print("Binary histograms and equality cases n<=16; all-shape RF maximum n<=12.")
    print("All permutations on arbitrary trees for RF n<=7 and rooted triplets n<=6.")


if __name__ == "__main__":
    check()
