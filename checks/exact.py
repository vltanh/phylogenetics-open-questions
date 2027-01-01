"""Exact integer checks for periodic replacements and the strict-row test."""

from collections import Counter
from itertools import combinations_with_replacement, product

from verify import distance, words


def weights(p, g):
    length, cap = g[0], len(g)-1
    assert p > 0 and length <= p*cap
    tight = [i for i, v in enumerate(g) if v == abs(i*p-length)]
    a = max(i for i in tight if i*p <= length)
    b = min((i for i in tight if length <= i*p), default=None)
    low, h = divmod(length, p)
    scale = p*(cap+1)**2
    weight = Counter({low: scale*(p-h)})
    if h:
        weight[low+1] = scale*h
    if a*p == length or b is None:
        weight[a] += 1
    else:
        weight[a] += p*b-length
        weight[b] += length-p*a
    return weight


def law(p, g):
    cap = len(g)-1
    w = weights(p, g)
    mass = sum(w.values())
    assert 0 < mass <= 2*p*p*(cap+1)**2
    for i, cost in enumerate(g):
        assert abs(i*p-g[0]) <= cost
        bill = sum(m*p*abs(i-j) for j, m in w.items())
        assert bill <= mass*cost
        if bill == mass*cost:
            assert any(p*abs(i-j) == cost+g[j] for j in w)
    return w


def check_rounding():
    for p in range(1, 5):
        for cap in range(6):
            for length in range(p*cap+1):
                for slack in product(range(3), repeat=cap):
                    g = (length,) + tuple(abs(p*i-length)+v for i, v in enumerate(slack, 1))
                    law(p, g)
    for u in words(3)[1:]:
        for a in words(4):
            law(len(u), tuple(distance(a, u*j) for j in range(7)))


def check_placements():
    for u, v in product(('a', 'ab', 'ba'), repeat=2):
        for a, b in product(words(2), repeat=2):
            count = range(5)
            g = [[distance(piece, base*j) for j in count] for piece, base in [(a, u), (b, v)]]
            wa, wb = law(len(u), g[0]), law(len(v), g[1])
            mass = sum(wa.values())*sum(wb.values())
            X = {u*i + a + u*(1-i) + v*j + b + v*(1-j)
                 for i, j in product(range(2), repeat=2)}
            Z = {(c, e): u*(1+c) + v*(1+e) for c, e in product(count, repeat=2)}
            for row in words(3):
                costs = {key: distance(row, text) for key, text in Z.items()}
                bound = min(costs[c, e] + g[0][c] + g[1][e] for c, e in Z)
                bill = sum(wa[c]*wb[e]*costs[c, e] for c in wa for e in wb)
                actual = {distance(row, x) for x in X}
                assert bill <= mass*bound and max(actual) <= bound
                if bill == mass*bound:
                    assert actual == {bound}


def check_strict():
    pool = words(3)
    # For a fixed exposed interval the letter at the start can be replaced
    # at either end of a one-period gap.
    for u in ('a', 'b', 'ab'):
        for a in words(2):
            g = [distance(a, u*j) for j in range(5)]
            w = law(len(u), g)
            mass = sum(w.values())
            C = max(g)
            trials = (a+u, u+a)
            Z = [u*(1+j) for j in range(len(g))]
            matrix = {x: [distance(t, x) for t in pool] for x in set(trials + tuple(Z))}
            bounds = [min(matrix[x][i]+g[j] for j, x in enumerate(Z))
                      for i in range(len(pool))]
            strict = [sum(m*matrix[Z[j]][i] for j, m in w.items()) < mass*b
                      for i, b in enumerate(bounds)]
            for sample in combinations_with_replacement(range(len(pool)), 3):
                totals = {x: sum(row[i] for i in sample) for x, row in matrix.items()}
                for x in trials:
                    if totals[x] != min(totals.values()):
                        continue
                    selected = [i for i in sample if strict[i]]
                    if selected:
                        modifying = [i for i in selected if matrix[x][i] < bounds[i]]
                        assert len(selected) <= 2*C*mass*len(modifying)
                    else:
                        assert totals[trials[0]] == totals[trials[1]]


if __name__ == '__main__':
    check_rounding()
    check_placements()
    check_strict()
    print('Integer rounding, opposite endpoints, tied placements and strict rows passed.')
