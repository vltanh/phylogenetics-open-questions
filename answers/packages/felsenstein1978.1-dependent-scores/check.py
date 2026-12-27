"""Exact enumeration of the examples, with a score distribution for the rooted tree."""
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
import json
from pathlib import Path


def rooted(p):
    q, r = Q(2, 25), Q(1, 10)
    weights = Counter()
    for s, i, x, y, z in product(range(2), repeat=5):
        prob = prod(a if v else 1-a for a, v in zip((r, q, p, q, p), (s, i, x, y, z)))
        tip = (s or i or x, s or i or y, s or z)
        weights[tip] += prob
    assert sum(weights.values()) == 1
    return [weights[t] for t in ((1, 1, 0), (1, 0, 1), (0, 1, 1))]


def quartet(k, p):
    q = Q(2, 25) if k == 2 else Q(1, 25)
    votes = [Q(0)]*3
    orders = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]

    def kernel(a, b, r):
        return 1-r if a == b else r/(k-1)

    for a, b, c, d in product(range(k), repeat=4):
        prob = sum(kernel(0, j, q)*kernel(0, a, p)*kernel(0, b, q) *
                   kernel(j, c, p)*kernel(j, d, q) for j in range(k))
        for idx, order in enumerate(orders):
            x, y, z, w = [(a, b, c, d)[i] for i in order]
            vote = int(x == y and z == w and x != z)
            if vote:
                votes[idx] += prob
            score = min((u != v)+(x != u)+(y != u)+(z != v)+(w != v)
                        for u in range(k) for v in range(k))
            assert score == len({a, b, c, d})-1 + int(sorted(Counter((a, b, c, d)).values())
                                                       == [2, 2]) - vote
    u, v = 1-k*p/(k-1), 1-k*q/(k-1)
    assert votes[0]-votes[1] == Q(k-1, k*k)*(2*u*v-v*(u*u+v*v)+(k-2)*(1-v)*u*u*v*v)
    assert votes[1]-votes[2] == Q(k-1, k*k)*v*(u-v)**2
    return votes


def finite(rows, stay, times):
    # Differences of true and third support counts from the second.
    increments = ((1, 0), (-1, -1), (0, 1), (0, 0))
    den = lcm(*(x.denominator for row in rows for x in row))
    numerators = [[int(x*den) for x in row+[1-sum(row)]] for row in rows]
    chain = (stay.numerator, stay.denominator-stay.numerator)
    cur = Counter({(0, 0, 0): 1, (1, 0, 0): 1})
    ans = {}
    for n in range(1, max(times)+1):
        nxt = Counter()
        for (i, a, b), weight in cur.items():
            for x, (da, db) in zip(numerators[i], increments):
                for j in range(2):
                    nxt[j, a+da, b+db] += weight*x*chain[int(i != j)]
        cur = nxt
        if n in times:
            total = sum(cur.values())
            assert total == 2*(den*stay.denominator)**n
            result = [0]*4
            for (_, a, b), w in cur.items():
                z = [a, 0, b]
                maximum = max(z)
                result[z.index(maximum) if z.count(maximum) == 1 else 3] += w
            with localcontext() as ctx:
                ctx.prec = 20
                ans[str(n)] = [format(Decimal(x)/total, '.8f') for x in result]
    return ans


def results():
    out = {}
    for k in (0, 2, 4):
        slow, mean, fast = [quartet(k, x) if k else rooted(x)
                            for x in (Q(1, 20), Q(1, 4), Q(9, 20))]
        mix = [(a+b)/2 for a, b in zip(slow, fast)]
        assert mean[0] > mean[1] > mean[2] and mix[1] > max(mix[0], mix[2])
        out[str(k)] = [[str(a-b), str(b-c)] for a, b, c in (slow, fast, mean, mix)]
        if k == 0:
            out['rooted'] = {str(r): finite([slow, fast], r, (10, 50))
                             for r in (Q(0), Q(1, 2), Q(19, 20))}
    return out


if __name__ == '__main__':
    assert results() == json.loads(Path(__file__).with_name('results.json').read_text())
    print('Exact examples and finite sequence distributions agree.')
