"""Finite rational tests for the census estimates and exceptional channels."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import comb, gcd


def eye(d):
    return [[F(i == j) for j in range(d)] for i in range(d)]


def transpose(a):
    return list(map(list, zip(*a)))


def mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in transpose(b)] for row in a]


def plus(a, b):
    return [[x + y for x, y in zip(u, v)] for u, v in zip(a, b)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def power(a, k):
    v = eye(len(a))
    for _ in range(k):
        v = mul(v, a)
    return v


def zero(a):
    return not any(any(row) for row in a)


def positive_definite(a):
    assert transpose(a) == a
    a = [row[:] for row in a]
    while a:
        if a[0][0] <= 0:
            return False
        a = [[a[i][j] - a[i][0] * a[0][j] / a[0][0] for i in range(1, len(a))]
             for j in range(1, len(a))]
    return True


def companion(row):
    q = len(row)
    assert row[0] == 0 and min(row[1:]) > 0 and sum(row) == 1
    return [row, *eye(q)[:-1]]


def check_channel(name, row, sqrt_b, complex_pair=False):
    m = companion(row)
    d = len(row) - 1
    pi = [sum(row[i:]) for i in range(d + 1)]
    pi = [e / sum(pi) for e in pi]
    assert mul([pi], m) == [pi]
    L = next(n for n in range(1, 2 * d + 4) if all(min(r) > 0 for r in power(m, n)))
    a = [[sqrt_b * (m[j][i] - m[-1][i]) for j in range(d)] for i in range(d)]
    w = [[pi[0] * ((row[i] if i == j else 0) - row[i] * row[j])
          for j in range(d)] for i in range(d)]
    assert zero([w[0]]) and not positive_definite(w)
    if complex_pair:
        nil = plus(plus(mul(a, a), a), eye(d))
        assert not zero(nil) and zero(power(nil, 2))
    else:
        nil = plus(a, eye(d))
        assert not zero(power(nil, d - 1)) and zero(power(nil, d))
    g = scale(0, a)
    a_r = eye(d)
    for r in range(1, 129):
        g = plus(g, mul(mul(a_r, w), transpose(a_r)))
        a_r = mul(a_r, a)
        if r == 2:
            assert positive_definite(g)
            if d == 2:
                assert g == [[F(1, 3), F(-1, 3)], [F(-1, 3), F(5, 12)]]
            lower = F(1)
            while not positive_definite(plus(g, scale(-lower, eye(d)))):
                lower /= 2
            constant = 4 * d**2 * (comb(2 * d, d) - 1) / lower
            trace_w = sum(w[i][i] for i in range(d))
        if r >= 4 * d:
            assert positive_definite(plus(scale(constant, g),
                                          scale(-r, mul(a_r, transpose(a_r)))))
        if r in (40, 81, 128):
            for j in (0, 1, r // 2):
                late = mul(a_r, power(a, j))
                density_bound = (1 + constant * trace_w / r) ** j
                assert positive_definite(plus(scale(constant * density_bound, g),
                                              scale(-r, mul(late, transpose(late)))))
        if r in (16, 64, 128):
            v = [[F((-1) ** i * (i + 1)) for i in range(d)]]
            p = [mul(v, power(a, j))[0] for j in range(r + 1)]
            past = sum(sum(x * x for x in z) for z in p[:r - 1])
            future = sum(x * x for x in p[-1])
            assert (r // d - 1) * future <= d * (comb(2 * d, d) - 1) * past
    print(name, 'primitive power', L, 'stationary', list(map(str, pi)),
          'singular W, positive G2, polynomial and powers verified')
    return m, pi


def convolve(a, b):
    result = defaultdict(F)
    for (x, y), z in a.items():
        for (u, v), w in b.items():
            result[x + u, y + v] += z * w
    return result


def census_test(m, pi):
    laws = [{(int(i == 0), int(i == 1)): F(1)} for i in range(3)]
    for h in range(1, 4):
        next_laws = []
        for row in m:
            child = defaultdict(F)
            for coeff, law in zip(row, laws):
                if coeff:
                    for x, z in law.items():
                        child[x] += coeff * z
            pair = convolve(child, child)
            joint = convolve(pair, pair)
            assert sum(joint.values()) == 1 and all(x % 4 == 0 for x, _ in joint)
            next_laws.append(joint)
        laws = next_laws
        if h == 2:
            avg = [[F(0), F(0)], [F(0), F(0)]]
            for w, law in zip(pi, laws):
                mean = [sum(x[i] * p for x, p in law.items()) for i in range(2)]
                cov = [[sum((x[i] - mean[i]) * (x[j] - mean[j]) * p
                            for x, p in law.items()) for i in range(2)] for j in range(2)]
                avg = plus(avg, scale(w / 16, cov))
            assert avg == [[F(1, 3), F(-1, 3)], [F(-1, 3), F(5, 12)]]
    print('Direct census moments and residue class verified')


def lattice_test(m):
    # A reference point and generators for the group of support differences.
    roots = [((int(i == 0), int(i == 1)), set()) for i in range(3)]
    for h in range(1, 11):
        nxt = []
        for row in m:
            children = [root for c, root in zip(row, roots) if c]
            (x, y), _ = children[0]
            gens = set().union(*(g for _, g in children))
            gens.update((u - x, v - y) for (u, v), _ in children)
            nxt.append(((4 * x, 4 * y), gens))
        roots = nxt
        if h == 10:
            for (x, _), generators in roots:
                assert x % 4 == 0 and all(u % 4 == 0 for u, v in generators)
                assert gcd(*(abs(a * d - b * c) for (a, b), (c, d)
                             in combinations(generators, 2))) == 4
    print('Exact lattice at H=10 is 4Z x Z for each root')


for d in (2, 3, 5):
    p = [F(comb(d, i), d**i) - F(comb(d, i + 1), d**(i + 1)) for i in range(d + 1)]
    matrix, stationary = check_channel('real defective d=' + str(d), p, d)
    if d == 2:
        census_test(matrix, stationary)
        lattice_test(matrix)
check_channel('complex defective', [F(0), F(1, 4), F(1, 2), F(3, 16), F(1, 16)], 2, True)
