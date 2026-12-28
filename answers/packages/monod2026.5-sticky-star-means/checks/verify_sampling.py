"""Exact cut, spike and occupancy checks for the random sample bounds."""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb

from verify import distance, edge, osc
from verify_exchangeable import is_ultrametric, local


def cuts(n):
    pairs = list(combinations(range(n), 2))
    frames = list(permutations(range(n), 3))
    L = 2*len(pairs)
    T = len(frames)
    for bits in product((0, 1), repeat=len(pairs)):
        v = dict(zip(pairs, bits))
        k = 2*sum(bits)
        mixed = sum(len({v[edge(r, a)], v[edge(r, b)], v[edge(a, b)]}) > 1
                    for r, a, b in frames)
        y = [local(v, t) for t in frames]
        assert mixed == 3*sum(y) and sum(a*a for a in y) <= mixed
        assert 3*k*(L-k) <= (2*n+1)*mixed
        assert 3*min(k, L-k)*T <= 4*L*mixed
        if 0 < k < L:
            assert 6*(n-2) <= mixed
            if k in (2, L-2):
                assert 6*(n-2) == mixed
    for a in range(len(pairs)):
        v = {p: Q((i-a)**2 + 3*(i % 3), 5) for i, p in enumerate(pairs)}
        vals = sorted(set(v.values()))
        steps = [(y-x, {p: int(v[p] >= y) for p in pairs})
                 for x, y in zip(vals, vals[1:])]
        for t in frames:
            assert local(v, t) == sum(d*local(u, t) for d, u in steps)


def spikes(n):
    pairs = list(combinations(range(n), 2))
    samples = [{e: -int(e == p) for e in pairs} for p in pairs]
    assert all(is_ultrametric(n, s) and osc(s) == 1 for s in samples)
    for i, p in enumerate(pairs):
        for t in (Q(), Q(1, 137), Q(3, 4), Q(1)):
            v = {e: t*int(e == p) for e in pairs}
            loss = [distance(v, s)**2 for s in samples]
            assert loss == [1+(2*t+t*t)*int(j == i) for j in range(len(pairs))]
            assert Q(sum(loss), len(loss)) == 1+(2*t+t*t)/len(pairs)


def vacancies(M, m):
    defect = [M-len(set(word)) for word in product(range(M), repeat=m)]
    L = M*Q(M-1, M)**m
    assert Q(sum(defect), M**m) == L
    assert Q(sum(y*y for y in defect), M**m) <= L + L**2
    missing = sum(y > 0 for y in defect)
    assert missing == sum((-1)**(j+1)*comb(M, j)*(M-j)**m for j in range(1, M+1))
    assert Q(missing, M**m) >= L/(1+L)


if __name__ == "__main__":
    for n in range(3, 6):
        cuts(n)
    for n in range(3, 10):
        spikes(n)
    for M in (3, 6):
        for m in range(8):
            vacancies(M, m)
    print("PASS triangle counts, threshold decomposition, spike losses and missing-pair events")
