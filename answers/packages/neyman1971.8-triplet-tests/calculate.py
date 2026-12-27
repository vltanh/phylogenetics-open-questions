"""Exact tests on the triplet equality rows and the labelled pair tables."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path
import json


def scaled_sum(x, y):
    return tuple(i+j for i, j in zip(x, y, strict=True))


def decimal(x):
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 20
        return format(Decimal(x.numerator) / x.denominator, '.10g')


def symmetric(left, right):
    total = left + right
    return min(Q(1), Q(2*sum(comb(total, i) for i in range(min(left, right)+1)), 2**total))


def eq_test(row):
    y, x, c, m, z = row
    k, u, n = y+c+m, x+y, sum(row)
    values = {i: comb(k, i)*comb(n-k, u-i)*Q(3, 2)**i
              for i in range(max(0, u+k-n), min(k, u)+1)}
    odds = sum(w for j, w in values.items() if j >= y)/sum(values.values())
    guard = Q(sum(comb(n, i)*19**i*131**(n-i) for i in range(k+1)), 150**n)
    fixed = max(odds, guard) if y else Q(1)
    return dict(row=list(row), odds=decimal(odds), guard=decimal(guard),
                model1=decimal(fixed), symmetry=decimal(symmetric(c, m)),
                unknown_topology=decimal(max(fixed, symmetric(x, c), symmetric(x, m))))


def chain_test(first, second):
    n, m = sum(first), sum(second)
    cols = scaled_sum(first, second)

    def count(row):
        return prod(comb(t, a) for t, a in zip(cols, row, strict=True))

    observed = count(first)
    total = rare = 0
    for row in product(*(range(k+1) for k in cols[:-1])):
        if 0 <= n-sum(row) <= cols[-1]:
            w = count(row + (n-sum(row),))
            total += w
            rare += w if w <= observed else 0
    assert total == comb(n+m, n)
    return decimal(Q(rare, total))


@lru_cache(None)
def local(left, right, ends, discord, s):
    """Normalized upper bound for a vertex, with its observed skip count."""
    assert (ends-left-right) % 2 == 0 and (left+right-discord) % 2 == 0
    c = (ends-left-right)//2
    low, high = max(0, -c), min(left, right)
    seen = (left+right-discord)//2
    assert low <= seen <= high
    w = Q(1)
    mass, generating = Q(0), Q(0)
    for k in range(low, high+1):
        mass += w
        generating += w*s**k
        w *= Q((left-k)*(right-k), 2*(k+1)*(c+k+1))
    return generating/(mass * s**seen)


def search(edges, s):
    """Optimize the path length and the probability bound separately."""
    nodes = sorted({x for e in edges if e[0] != e[1] for x in e})
    n = len(nodes)
    graph = [[edges.get(''.join(sorted([x, y])), 0) if x != y else 0
              for y in nodes] for x in nodes]
    discord = [sum(row) for row in graph]
    ends = [d + 2*edges.get(x+x, 0) for x, d in zip(nodes, discord)]
    cuts = [0]*(1 << n)
    shortest = [0]*(1 << n)
    upper = [Q(1)]*(1 << n)
    for mask in range(1, 1 << n):
        lowbit = mask & -mask
        j = lowbit.bit_length()-1
        cuts[mask] = cuts[mask ^ lowbit] + discord[j] - 2*sum(
            graph[j][v] for v in range(n) if mask & (1 << v))
        sub = mask
        cost, most = sum(discord)*n + 1, Q(0)
        while sub:
            bit = sub & -sub
            i = bit.bit_length()-1
            last = mask ^ bit
            factor = local(cuts[last], cuts[mask], ends[i], discord[i], s)
            most = max(most, upper[last]*factor)
            cost = min(cost, shortest[last] + cuts[mask])
            sub ^= bit
        upper[mask], shortest[mask] = most, cost
    assert cuts[-1] == 0
    return sum(discord)//2, shortest[-1], upper[-1]


def repeated(edges):
    mismatch = {e: v for e, v in edges.items() if e[0] != e[1]}
    n = sum(mismatch.values())
    r = max(mismatch.values(), default=0)
    tail = Q(sum(comb(n, i)*189**(n-i) for i in range(r, n+1)), 190**n)
    return [r, decimal(min(Q(1), 190*tail))]


def results(data):
    a, b = data['HBA'], data['HBB']
    h, k = a['counts'], b['counts']
    series = [eq_test(row) for row in (h, k, scaled_sum(h, k))]
    pairs, repeat = {}, {}
    for j in ('AC', 'AM', 'CM'):
        x, y = Counter(a['pairs'][j]), Counter(b['pairs'][j])
        out, repeat[j] = [], []
        for edges in [x, y, x+y]:
            repeat[j].append(repeated(edges))
            tails = []
            for s in (2, 4, 8):
                size, length, p = search(edges, s)
                tails.append(decimal(min(Q(1), p)))
            out.append([size, length, *tails])
        pairs[j] = out
    rows = [eq_test([2*j, 37-j, 6-j, 6-j, 238+j]) for j in range(7)]
    return dict(modern=series, historical=rows, chains=chain_test(h, k), path=pairs, repeat=repeat)


if __name__ == '__main__':
    here = Path(__file__).resolve().parent
    actual = results(json.loads((here/'observations.json').read_text()))
    assert actual == json.loads((here/'results.json').read_text())
    print('The conditional tests and full ordering bounds agree with the tables.')
