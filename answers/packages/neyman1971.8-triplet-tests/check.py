"""Independent finite checks of the probability identities and optimization."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, prod

from calculate import local, search


def triplets():
    for n in (2, 3, 5, 20):
        for v, w in ((Q(9, 10), Q(9, 10)), (Q(0), Q(0)),
                     (Q(1), Q(1, 4)), (Q(15, 16), Q(2, 3))):
            def row(t):
                return [t*(i == 0)+(1-t)/n for i in range(n)]
            probs = Counter()
            for (a, p), (c, q), (m, r) in product(enumerate(row(w)), enumerate(row(v)),
                                                    enumerate(row(v))):
                probs[c != m, a not in (c, m)] += p*q*r
            d = Q(n-1, n)*(1-v*v)
            a = Q(n-1, n)*(1-w*v*(2+(n-2)*v)/(1+(n-1)*v*v))
            b = Q(n-2, n)*(1-2*w*v/(1+v))
            assert probs[True, True] == d*b and probs[False, True] == (1-d)*a
            assert probs[True, False] == d*(1-b) and probs[False, False] == (1-d)*(1-a)
            if v >= Q(9, 10):
                assert 2*b*(1-a) <= 3*a*(1-b)


def direct(edges, order, s):
    arcs = [tuple(sorted((order.index(u), order.index(v))))
            for (u, v), count in edges.items() for _ in range(count)]
    margin, ks, ratio = [], [], Q(1)
    for j in range(len(order)):
        left = sum(u < j <= v for u, v in arcs)
        right = sum(u <= j < v for u, v in arcs)
        k = sum(u < j < v for u, v in arcs)
        equal = arcs.count((j, j))
        c, upper = equal-k, min(left, right)
        b = {i: Q(comb(left, i)*comb(right, i)*factorial(i),
                  2**i*factorial(c+i)) for i in range(max(0, -c), upper+1)}
        r = sum(w*s**i for i, w in b.items())/(sum(b.values()) * s**k)
        degree = sum((u == j) + (v == j) for u, v in arcs)
        assert r == local(left, right, degree, degree-2*equal, s)
        margin.append((left, right, degree))
        ks.append(k)
        ratio *= r
    return sum(v-u for u, v in arcs), ratio, tuple(margin), tuple(ks)


def permutations_check():
    for sample in ('AA BC BC BD CE DE FF', 'AB BC CE AC AD EB EA CF CC', 'FF AA'):
        edges = Counter(''.join(sorted(i)) for i in sample.split())
        n, length, bound = search(edges, 4)
        all_orders = [direct(edges, p, 4) for p in permutations('ABCDEF')]
        assert length == min(i[0] for i in all_orders)
        assert bound == max(i[1] for i in all_orders)
        assert n == sum(x for (a, b), x in edges.items() if a != b)


def strata():
    # Unnormalized symmetric TP2 law for ordered pairs, with both orientations pooled.
    alphabet = 'ABCD'
    pairs = {a+b: (1 if a == b else 2)*Q(1, 2**((i-j)**2))
             for i, a in enumerate(alphabet) for j, b in enumerate(alphabet) if i <= j}
    groups = defaultdict(Counter)
    for sample in combinations_with_replacement(pairs, 5):
        counts = Counter(sample)
        weight = prod(pairs[k]**i/factorial(i) for k, i in counts.items())
        _, r, margins, spans = direct(counts, alphabet, 4)
        groups[margins][spans, r] += weight
    strict = False
    for margins, table in groups.items():
        mean = sum(w/r for (_, r), w in table.items())
        assert mean <= sum(table.values())
        strict |= mean < sum(table.values())
        for j, (left, right, ends) in enumerate(margins):
            c = (ends-left-right)//2
            rows = defaultdict(Counter)
            for (x, _), mass in table.items():
                rows[x[:j]+x[j+1:]][x[j]] += mass
            for row in rows.values():
                for k in range(max(0, -c), min(left, right)):
                    assert 2*(k+1)*(c+k+1)*row[k+1] <= (left-k)*(right-k)*row[k]
    assert strict


if __name__ == '__main__':
    triplets()
    permutations_check()
    strata()
    print('Triplet identities, order optimization, conditional recurrences and moments hold.')
