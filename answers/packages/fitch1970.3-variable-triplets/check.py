"""Exact probabilities in a finite model of exchangeable triplets."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import json


# Multiplicities out of nine choices of position and new letter.
CHANGE = (((1, 9),), ((0, 1), (1, 2), (2, 6)),
          ((1, 2), (2, 4), (3, 3)), ((2, 3), (3, 6)))
TOUCH = (((1, 9),), ((1, 3), (2, 6)), ((2, 6), (3, 3)), ((3, 9),))


def tagged(n, c, b, limit, matrix=CHANGE):
    a = Q(c, n)
    x = {(True, 0): a, (False, 0): 1 - a}
    for step in range(limit + 1):
        assert sum(x.values()) == 1
        yield n * (x.get((True, 2), 0) + x.get((False, 2), 0))
        y = defaultdict(Q)
        for (active, k), p in x.items():
            hit = Q(active, c)
            gain = b * active + (1 - b) * a
            for status, weight in ((True, gain), (False, 1 - gain)):
                y[status, k] += p * weight * (1 - hit)
                for r, v in matrix[k]:
                    y[status, r] += p * weight * hit * v / 9
        x = y


@lru_cache(None)
def move(t, i, j):
    u = list(t)
    u[i] -= 1
    u[j] += 1
    return tuple(u)


def histogram(n, c, b, limit):
    """Endpoint joint law of total distance and number of doubles."""
    assert 1 <= c <= n and 0 <= b <= 1
    choices = comb(n, c)
    shapes = [(i, j, k, c-i-j-k) for i in range(c + 1)
              for j in range(c-i + 1) for k in range(c-i-j + 1)]

    @lru_cache(None)
    def redraw(t):
        weights = [(s, prod(comb(i, j) for i, j in zip(t, s))) for s in shapes
                   if all(i >= j for i, j in zip(t, s))]
        assert sum(x[1] for x in weights) == choices
        return weights

    keep = choices * b.numerator
    fresh = b.denominator - b.numerator
    divisor = 1
    x = {((n, 0, 0, 0), (c, 0, 0, 0)): 1}
    for step in range(limit + 1):
        masses = defaultdict(int)
        for (t, a), v in x.items():
            masses[t[1] + 2*t[2] + 3*t[3], t[2]] += v
        assert sum(masses.values()) == divisor
        yield {k: Q(v, divisor) for k, v in masses.items()}
        if step == limit:
            return
        y = defaultdict(int)
        reset = defaultdict(int)
        for (t, a), v in x.items():
            for i, count in enumerate(a):
                if count:
                    for j, num in CHANGE[i]:
                        value = v * count * num
                        u = move(t, i, j)
                        if keep:
                            y[u, move(a, i, j)] += value * keep
                        if fresh:
                            reset[u] += value * fresh
        for t, v in reset.items():
            for a, weight in redraw(t):
                y[t, a] += v * weight
        x = y
        divisor *= 9*c*b.denominator*choices


def summarize(n, c, b, limit):
    mass, hits = defaultdict(Q), defaultdict(Q)
    direct = list(tagged(n, c, b, limit))
    visible = []
    for step, pmf in enumerate(histogram(n, c, b, limit)):
        assert sum(p * d for (_, d), p in pmf.items()) == direct[step]
        den, num = Q(0), Q(0)
        for (m, d), p in pmf.items():
            mass[m] += p
            hits[m] += p * d
            if m == step:
                den += p
                num += p * d
        visible.append(num / den if den else None)
    # Equal prior mass for all true event counts from zero through limit.
    conditional = [hits[m] / mass[m] if mass[m] else None for m in range(limit + 1)]
    return direct, visible, conditional


BINS = ((2, 7, 16, 10), (9, 30, 10, 22))


def full(n, c, b, limit):
    """Propagate labeled triplets on a four-letter alphabet."""
    masks = list(combinations(range(n), c))
    x = {(m, (0,) * (3*n)): Q(1, len(masks)) for m in masks}
    for step in range(limit + 1):
        pmf = defaultdict(Q)
        for (_, seq), mass in x.items():
            k = [sum(int(v != 0) for v in seq[i:i+3]) for i in range(0, 3*n, 3)]
            pmf[sum(k), k.count(2)] += mass
        yield dict(pmf)
        if step == limit:
            return
        y = defaultdict(Q)
        for (m, seq), mass in x.items():
            for i, j, a in product(m, range(3), range(4)):
                pos = 3*i + j
                if seq[pos] == a:
                    continue
                z = seq[:pos] + (a,) + seq[pos+1:]
                for r in masks:
                    weight = (1-b)/len(masks) + b*(r == m)
                    if weight:
                        y[r, z] += mass * weight / (9*c)
        x = y


def test():
    for n, c in ((1, 1), (2, 1), (2, 2), (3, 2)):
        for b in (Q(0), Q(1, 2), Q(1)):
            assert list(histogram(n, c, b, 3)) == list(full(n, c, b, 3))
            direct, visible, _ = summarize(n, c, b, 3)
            u, q = Q(1, n), Q(1, c)
            r = u + (q-u)*b
            s = u + (q-u)*b*b
            assert direct[2] == 2*r/3
            assert direct[3] == 2*(2*r+s)/3 - 14*r*r/9
            assert list(tagged(n, c, b, 3, TOUCH))[3] == direct[3]+2*r*r/9
            x, y = visible[2:4]
            assert 3*x/(2+x) == r
            assert (y*(9+2*r*r)+18*r*r)/(6+3*y) - 2*r == s
            if r != u:
                assert (s-u)/(r-u) == b and u+(r-u)/b == q
    # Check all endpoint coefficients in the asymmetric example.
    for matrix in (CHANGE, TOUCH):
        def propagate(c, h, l, d):
            a = Q(c, 12)
            x = {(True, 0): a, (False, 0): 1-a}
            for _ in range(31):
                yield [sum(v for (_, k), v in x.items() if k == j) for j in range(4)]
                y = defaultdict(Q)
                for (active, k), v in x.items():
                    prob = Q(active, c)
                    other = l if active else d
                    for status in (True, False):
                        y[status, k] += v * (1-prob) * (other if status else 1-other)
                        for j, num in matrix[k]:
                            y[status, j] += v * prob * (h if status else 1-h) * num / 9
                x = y
        assert list(propagate(4, Q(2, 3), Q(2, 3), Q(1, 6))) == list(
            propagate(2, Q(1, 3), Q(5, 6), Q(1, 12)))


def coefficient(pmf, k, t):
    from math import lcm
    den = lcm(*(p.denominator for p in pmf.values()))
    weights = {d: int(p*den) for d, p in pmf.items()}
    assert sum(weights.values()) == den
    row = {0: 1}
    for _ in range(k):
        y = defaultdict(int)
        for m, p in row.items():
            for d, w in weights.items():
                if m+d <= t:
                    y[m+d] += p*w
        row = y
    return Q(row.get(t, 0), den**k)


def fmt(r):
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 18
        return format(Decimal(r.numerator) / r.denominator, '.10g')


def compare(c, b, limit):
    x = list(histogram(82, c, b, limit))
    likelihood = Q(1)
    expected = []
    for lo, hi, k, observed in BINS:
        row = defaultdict(Q)
        for pmf in x:
            for (m, d), p in pmf.items():
                if lo <= m <= hi:
                    row[d] += p
        mass = sum(row.values())
        assert mass > 0
        dist = {d: p/mass for d, p in row.items()}
        expected.append(fmt(k * sum(d*p for d, p in dist.items())))
        likelihood *= coefficient(dist, k, observed)
    return dict(active=c, retention=str(b), limit=limit,
                means=expected, joint=fmt(likelihood))


def tables():
    ranges = {}
    for label, v in zip(('events', 'shortest', 'prior'), summarize(82, 4, Q(1, 2), 40)):
        ranges[label] = []
        for lo, hi, k, _ in BINS:
            z = {m: k*v[m] for m in range(lo, hi+1)}
            args = [op(z, key=z.get) for op in (min, max)]
            ranges[label].append(dict(lengths=args, values=[fmt(z[m]) for m in args]))
    models = [compare(c, b, limit) for c, b in
              [(4, Q(0)), (4, Q(1, 2)), (4, Q(3, 4)), (5, Q(3, 4)), (10, Q(1))]
              for limit in (30, 40)]
    return dict(bounds=ranges, conditional=models)


if __name__ == '__main__':
    test()
    computed = tables()
    assert computed == json.loads(Path(__file__).with_name('results.json').read_text())
    print('Exact recursions, direct histories, inversions and tabulated values agree.')
