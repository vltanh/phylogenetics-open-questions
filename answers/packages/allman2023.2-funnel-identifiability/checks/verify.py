"""Exact small coalescent experiments. Use fractions for survival and route masses."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
import random


def join(a, b):
    return tuple(sorted((a, b), key=str))


def merge(forest, i, j):
    return tuple(x for k, x in enumerate(forest) if k not in (i, j)) + (join(forest[i], forest[j]),)


@cache
def above_root(forest):
    if len(forest) == 1:
        return {forest[0]: F(1)}
    out = defaultdict(F)
    pairs = list(combinations(range(len(forest)), 2))
    for i, j in pairs:
        for t, w in above_root(merge(forest, i, j)).items():
            out[t] += w / len(pairs)
    return dict(out)


def population(forest, y):
    """Kingman transition across a finite interval, y = exp(-duration)."""
    if len(forest) == 2:
        yield forest, y
        yield merge(forest, 0, 1), 1-y
    else:
        assert len(forest) == 3
        yield forest, y**3
        once = (y-y**3) / 2
        twice = (1-y**3-3*once) / 3
        for i, j in combinations(range(3), 2):
            m = merge(forest, i, j)
            yield m, once
            yield merge(m, 0, 1), twice


def entry(tip, sibling, active, s):
    if not active:
        yield (tip, sibling), F(1)
        return
    yield (tip, sibling, "h"), s
    yield (join(tip, "h"), sibling), 1-s


def trees(routes, yb, ya):
    """Integrate over routes and all finite and ancestral merger histories."""
    law = defaultdict(F)
    for arm, s, w in routes:
        assert arm in "ba" and 0 < s < 1 and w > 0
        for (b, pb), (a, pa) in product(entry("b", "c", arm == "b", s),
                                        entry("a", "d", arm == "a", s)):
            for (i, pi), (j, pj) in product(population(b, yb), population(a, ya)):
                for tree, pr in above_root(i+j).items():
                    law[tree] += w*pb*pa*pi*pj*pr
    assert sum(law.values()) == 1 and all(w >= 0 for w in law.values())
    return dict(law)


def clades(t):
    if isinstance(t, str):
        return {frozenset(t)}
    left, right = map(clades, t)
    return left | right | {frozenset().union(*left, *right)}


ORDERS = ("bcda", "hcda", "hbda", "hbca", "hbcd")


@cache
def resolve(t, labels):
    indices = set()
    for side in clades(t):
        hit = side.intersection(labels)
        if len(hit) == 2:
            if labels[0] not in hit:
                hit = set(labels) - hit
            partner, = hit - {labels[0]}
            indices.add(labels.index(partner) - 1)
    assert len(indices) == 1
    return indices.pop()


def margins(law):
    out = [[F(0)] * 3 for _ in ORDERS]
    for t, p in law.items():
        for i, labels in enumerate(ORDERS):
            out[i][resolve(t, labels)] += p
    return out


def getobs(rows):
    """Recover the internal survival and attachment summaries from quartet CFs."""
    x = 1 - (rows[0][0] - rows[0][1])
    g = (rows[1][0] - rows[1][1]) / (1-x)
    u = g - (rows[4][0] - rows[4][1])
    v = 1 - g - (rows[1][2] - rows[1][1])
    return x, g, u, v


def summary(routes):
    g = sum(w for a, _, w in routes if a == 'b')
    return (g, *(sum(s*w for a, s, w in routes if a == label) for label in 'ba'))


def compress(routes):
    g, u, v = summary(routes)
    return [('b', u/g, g), ('a', v/(1-g), 1-g)]


def refine(routes):
    """Split the least survival on arm b at equal mass."""
    order = sorted((s, w) for a, s, w in routes if a == 'b')
    s, w = order[0]
    next_s = order[1][0] if len(order) > 1 else F(1)
    d = min(s, next_s-s)/2
    other = [p for p in routes if p != ('b', s, w)]
    return other + [('b', s-d, w/2), ('b', s+d, w/2)]


def time_curve(routes, arm, end, z):
    return sum(w * max(0, 1 - end*s/z) for a, s, w in routes if a == arm)


def recover_time(routes, arm, end, t, h):
    def f(z):
        return z*time_curve(routes, arm, end, z)
    return (f(t+h)-2*f(t)+f(t-h))/h


def wiring(routes):
    """Build a binary network in exponential time and certify its level."""
    [(sa, wa)] = [(s, w) for a, s, w in routes if a == "a"]
    order = sorted(((s, w) for a, s, w in routes if a == "b"), reverse=True)
    k = len(order)
    end = 2 / min(sa, order[-1][0])
    age = {x: F(1) for x in "abcdh"}
    age.update(root=2*end, ad=end, bc=end, A=end*sa)
    b = [f"B{i}" for i in range(k)]
    r = [f"R{i}" for i in range(k)]
    arcs = [("root", "ad"), ("root", "bc"), ("ad", "A"), ("ad", "d"),
            ("A", "a"), ("bc", "c"), ("bc", b[0]), (r[-1], "h")]
    partial = wa
    gammas = []
    for i, (s, w) in enumerate(order):
        age[b[i]] = s*end
        age[r[i]] = 1 + F(k-i, k+1)
        arcs.extend([(b[i], "b" if i == k-1 else b[i+1]), (b[i], r[i]),
                     ("A" if i == 0 else r[i-1], r[i])])
        partial += w
        gammas.append(w/partial)
    assert partial == 1
    rem = F(1)
    for i in reversed(range(k)):
        assert rem*gammas[i] == order[i][1] and 0 < gammas[i] < 1
        rem *= 1-gammas[i]
    assert rem == wa
    assert all(age[u] > age[v] for u, v in arcs)
    for x in age:
        degree = (sum(v == x for _, v in arcs), sum(u == x for u, _ in arcs))
        expected = (0, 2) if x == "root" else (1, 0) if x in set("abcdh") else (
            (2, 1) if x in r else (1, 2))
        assert degree == expected
    cycle = ["root", "ad", "A", *r, *reversed(b), "bc"]
    assert len(set(cycle)) == len(cycle) and set(cycle) == set(age)-set("abcdh")
    assert all((u, v) in arcs or (v, u) in arcs for u, v in zip(cycle, cycle[1:]+cycle[:1]))
    return end


def tri(u, v):
    c = (1-u-v)/3
    return [c+u, c, c+v]


def test():
    g = F(2, 5)
    initial = routes = [('a', F(1, 2), 1-g), ('b', F(2, 3), g)]
    base = trees(routes, F(1, 2), F(1, 2))
    assert len(base) == 105
    for level in range(1, 10):
        end = wiring(routes)
        assert len(routes) == level+1 and summary(routes) == summary(initial)
        assert trees(routes, F(1, 2), F(1, 2)) == base
        union = sorted({F(1), end} | {s*end for _, s, _ in routes+initial})
        for arm in 'ab':
            for j in range(1, len(union)-1):
                t = union[j]
                h = min(t-union[j-1], union[j+1]-t)
                assert recover_time(routes, arm, end, t, h) == sum(
                    w for a, s, w in routes if a == arm and s*end == t)
        routes = refine(routes)
    rng = random.Random(1191)
    for _ in range(48):
        pts = [(a, s, rng.randrange(1, 20)) for a in "ab"
               for s in rng.sample(range(1, 19), rng.randrange(1, 6))]
        total = sum(n for _, _, n in pts)
        events = [(a, F(s, 19), F(n, total)) for a, s, n in pts]
        yb, ya = [F(rng.randrange(1, 17), 17) for _ in 'ba']
        x = yb*ya
        law = trees(events, yb, ya)
        assert law == trees(compress(events), yb, ya)
        rows = margins(law)
        g, u, v = summary(events)
        assert getobs(rows) == (x, g, u, v)
        assert rows == [tri(1-x, F(0)), tri(g*(1-x), 1-g-v), tri(g-x*u, 1-g-v),
                        tri(g-u, 1-g-x*v), tri(g-u, (1-g)*(1-x))]
    print("Exact merger histories, quartet inversion, timed recovery and network wiring passed.")


if __name__ == "__main__":
    test()
