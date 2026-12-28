"""Independent tree enumeration, scaffold comparison, and majority checks."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb
from random import Random

from complete import decide, display_score, exact, lower_bound, normalize, sampled_scaffolds


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return labels
    out = []
    for n in range(1, len(labels)):
        for left in combinations(labels, n):
            if labels[0] != left[0]:
                continue
            right = tuple(x for x in labels if x not in left)
            out.extend((l, r) for l in trees(left) for r in trees(right))
    return tuple(out)


def distances(tree):
    paths = {}
    def visit(t, prefix):
        if isinstance(t, int):
            paths[t] = prefix
        else:
            visit(t[0], prefix + (0,))
            visit(t[1], prefix + (1,))
    visit(tree, ())
    def dist(x, y):
        u, v = paths[x], paths[y]
        common = sum(1 for i in range(1, min(len(u), len(v)) + 1) if u[:i] == v[:i])
        return len(u) + len(v) - 2 * common
    return {(x, y): dist(x, y) for x in paths for y in paths}


def displays(d, row):
    a, b, c, e = row
    return d[a, b] + d[c, e] < d[a, c] + d[b, e]


def topology(q, idx):
    a, b, c, d = q
    return [(a,b,c,d), (a,c,b,d), (a,d,b,c)][idx]


def samples(n, rng):
    sets = tuple(combinations(range(n), 4))
    if n <= 5:
        return ([topology(q, i) for q, i in zip(sets, votes)]
                for votes in product(range(3), repeat=len(sets)))
    return ([topology(q, rng.randrange(3)) for q in sets] for _ in range(8))


def check_dp():
    rng = Random(196)
    checked = 0
    for n in range(4, 9):
        distances_list = [distances((0, t)) for t in trees(tuple(range(1, n)))]
        for rows in samples(n, rng):
            opt = max(sum(displays(d, row) for row in rows) for d in distances_list)
            score, tree = exact(n, normalize(n, rows))
            assert score == opt == sum(displays(distances(tree), row) for row in rows)
            assert score >= Fraction(len(rows), 3) + lower_bound(n)
            for candidate in sampled_scaffolds(n, rng):
                assert display_score(candidate, normalize(n, rows)) == sum(displays(distances(candidate), q) for q in rows)
            sampled = decide(n, rows, 0, True, rng)
            assert sampled["score"] == sum(displays(distances(sampled["tree"]), q) for q in rows)
            assert 3*sampled["score"] >= len(rows)
            for k in {0, max(0, opt - (len(rows) + 2) // 3), opt - (len(rows) + 2) // 3 + 1}:
                assert decide(n, rows, k)["yes"] == (3*opt >= len(rows)+3*k)
            checked += 1
    return checked


def check_projection():
    def color(tag, bit):
        if tag == 0:
            return bit
        if tag == 1:
            return 2 + bit
        return 2*bit if tag < 4 else 0

    def embed(colors, group):
        bins = []
        for i in range(4):
            vertices = [v for v, c in enumerate(colors) if c == i]
            t = None
            for v in vertices:
                t = v if t is None else (t, v)
            bins.append(t)
        def join(a, b):
            return b if a is None else a if b is None else (a,b)
        return join(join(bins[0], bins[group]), join(bins[1], bins[5-group]))

    def parity(bits):
        return (-1)**sum(bits)

    def contrast(cols):
        q = (0,1,2,3)
        return int(displays(distances(embed(cols, 2)), q)) - int(displays(distances(embed(cols, 3)), q))

    table = {cols: contrast(cols) for cols in product(range(4), repeat=4)}
    masks = tuple(product(range(2), repeat=4))
    for tags in product(range(5), repeat=4):
        for bits in masks:
            value = sum(parity(g)*table[tuple(color(t, b ^ (g[t] if t < 4 else 0))
                        for t, b in zip(tags, bits))] for g in masks)
            raw = -2 if {0, 1} in (set(tags[:2]), set(tags[2:])) else 1
            assert value == (raw*parity(bits) if set(tags)==set(range(4)) else 0)
    assert sum(abs(-2 if {0,1} in (set(p[:2]), set(p[2:])) else 1)
               for p in permutations(range(4))) == 32
    return 5**4 * 2**4


def check_majority():
    rng = Random(196)
    for h in range(1, 11):
        bits = list(product((-1,1), repeat=h))
        expected = Fraction(comb(h-1,(h-1)//2), 2**(h-1))
        assert Fraction(sum((1 if sum(s)>=0 else -1)*s[0] for s in bits), 2**h)==expected
        for _ in range(20):
            a = [rng.randrange(-9,10) for _ in range(h)]
            lhs = sum(abs(sum(v*b for v,b in zip(a,s))) for s in bits)
            assert lhs >= 2**h * expected * sum(map(abs,a))
    for n in range(4,1001):
        assert lower_bound(n) >= Fraction((n//4)**2,96)


if __name__ == "__main__":
    print("scaffold contrasts checked:", check_projection())
    check_majority()
    print("complete profiles compared with full tree enumeration:", check_dp())
