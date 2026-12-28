#!/usr/bin/env python3
"""Independent exact checks; these checks do not replace the infinite proof.

The eight-step polynomial positivity certificates cover every n >= 4.
Literal DNA-word walks independently check the radial model.  The finite
score census uses rational exponential enclosures, not float ranking.
Only the Python standard library is required.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parents[1]


def trim(p):
    p = list(p)
    while len(p) > 1 and not p[-1]:
        p.pop()
    return p


def add(p, q):
    return trim([(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def scale(p, a):
    return trim([a*x for x in p])


def mul(p, q):
    r = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] += x*y
    return trim(r)


def shift(p, s):
    return trim([sum(p[j]*comb(j, i)*s**(j-i) for j in range(i, len(p)))
                 for i in range(len(p))])


def evaluate(p, n):
    return sum(x*n**i for i, x in enumerate(p))


def walk_polynomials(K=8):
    rows = [[[1]] + [[0] for _ in range(K+2)]]
    for _ in range(K):
        prev = rows[-1]
        row = []
        for d in range(K+2):
            down = scale(prev[d-1], d) if d else [0]
            same = scale(prev[d], 2*d)
            up = mul([-3*d, 3], prev[d+1]) if d+1 < len(prev) else [0]
            row.append(add(add(down, same), up))
        rows.append(row)
    return rows


def radial_counts(n, K):
    rows = [[1] + [0]*n]
    for _ in range(K):
        p = rows[-1]
        rows.append([(d*p[d-1] if d else 0) + 2*d*p[d] +
                     (3*(n-d)*p[d+1] if d < n else 0) for d in range(n+1)])
    return rows


def literal_walk_check(n, K):
    radial = radial_counts(n, K)
    counts = {tuple([0]*n): 1}
    checked = 0
    maximum8 = None
    for j in range(K+1):
        assert sum(counts.values()) == (3*n)**j
        for word, value in counts.items():
            d = sum(x != 0 for x in word)
            assert value == radial[j][d]
            checked += 1
        if j == 8:
            maximum8 = max(counts.values())
            assert maximum8 == counts[tuple([0]*n)]
        new = Counter()
        for word, value in counts.items():
            for i in range(n):
                for a in range(4):
                    if a != word[i]:
                        changed = word[:i] + (a,) + word[i+1:]
                        new[changed] += value
        counts = new
    return {'length': n, 'through_jumps': K, 'word_checks': checked,
            'maximum8': maximum8}


def exp_bounds(N=30):
    lo = sum((F(1, factorial(k)) for k in range(N+1)), F(0))
    # Geometric majorant for all terms past N, using ratios <= 1/(N+1).
    hi = lo + F(1, factorial(N)*N)
    assert lo > F(5, 2)
    return lo, hi


def power_bounds(lo, hi, k):
    return (lo**k, hi**k) if k >= 0 else (1/hi**(-k), 1/lo**(-k))


def rational_score_part(n, t, counts, radial):
    a, b, c = counts
    result = F(1)
    for k in counts:
        result *= F(k**k, factorial(k)) * t**k
    for j in (a+b, a+c, b+c):
        result *= F(radial[j][2], (3*n)**j)
    return result


def score_census(n, t, K=8):
    radial = radial_counts(n, 2*K)
    lo, hi = exp_bounds()
    middle = (1, 1, 1)
    corners = {(0, 2, 2), (2, 0, 2), (2, 2, 0)}
    raw_m = rational_score_part(n, t, middle, radial)
    raw_f = rational_score_part(n, t, (0, 2, 2), radial)
    checked = 0
    for counts in product(range(K+1), repeat=3):
        raw = rational_score_part(n, t, counts, radial)
        total = sum(counts)
        if counts == middle:
            assert raw == raw_m
        elif counts in corners:
            assert total == 4 and raw == raw_f
        else:
            _, upper = power_bounds(lo, hi, 4-total)
            assert raw * upper < raw_f, (n, t, counts)
        if counts != middle:
            _, upper = power_bounds(lo, hi, 3-total)
            assert raw * upper < raw_m, (n, t, counts)
        checked += 1
    # The ratio's only transcendental factor is exp(-1).
    assert raw_f/raw_m == F(8*(9*n+2), 9*n*n)*t
    return {'length': n, 'attenuation': str(t), 'count_bound': K,
            'exact_rank_checks': checked}


def realization_check(n):
    words = [tuple([a, a]+[0]*(n-2)) for a in range(3)]
    possible_centers = []
    for z in product(range(4), repeat=n):
        ds = [sum(a != b for a, b in zip(z, x)) for x in words]
        if max(ds) <= 1:
            possible_centers.append(z)
    assert not possible_centers
    for center in range(3):
        for target in range(3):
            if target == center:
                assert words[target] == words[center]
            else:
                mid = (target,) + words[center][1:]
                path = [words[center], mid, words[target]]
                assert all(sum(a != b for a, b in zip(x, y)) == 1
                           for x, y in zip(path, path[1:]))
    return {'length': n, 'centers_examined': 4**n, 'radius_one_centers': 0,
            'realizable_corner_witnesses': 3}


def main():
    rows = walk_polynomials()
    expected8 = [
        [0,39504,-65268,18900,8505],
        [-16000,110880,-161280,68040],
        [483968,-562464,141120,22680],
        [-56448,-352800,196560],
        [-1040256,433440,45360],
        [-201600,342720], [524160,60480], [282240], [40320]]
    assert rows[8][:9] == expected8
    shell_certificates = []
    for d in range(1, 9):
        delta = add(rows[8][0], scale(rows[8][d], -1))
        shifted = shift(delta, max(4, d))
        assert all(c >= 0 for c in shifted)
        shell_certificates.append({'distance': d, 'shift': max(4, d),
                                   'coefficients_ascending': shifted})
    low_certificates = []
    for j in (3, 5, 6, 7):
        if j == 3:
            delta = add(rows[4][2], scale(mul([0,3], rows[3][2]), -1))
        else:
            factor = [0]*(j-4)+[3**(j-4)]
            delta = add(mul(rows[4][2], factor), scale(rows[j][2], -1))
        shifted = shift(delta, 4)
        assert all(c >= 0 for c in shifted)
        low_certificates.append({'jumps': j, 'coefficients_ascending': shifted})
    delta_return = add(mul(rows[4][2], [0,0,0,0,81]), scale(rows[8][0], -1))
    shifted_return = shift(delta_return, 4)
    assert all(c >= 0 for c in shifted_return)
    report = {
        'status': 'passed',
        'scope': 'Exact symbolic certificates and independent finite checks; Lean was not run.',
        'shell_certificates': shell_certificates,
        'low_step_certificates': low_certificates,
        'return_comparison_coefficients_ascending': shifted_return,
        'literal_walk_checks': [literal_walk_check(n, 10) for n in (4,5,6)],
        'score_censuses': [score_census(n, t) for n in (4,5,8,16)
                          for t in (F(1), F(1,2), F(1,10))],
        'literal_realization': [realization_check(n) for n in (4,5,6)]}
    report['totals'] = {
        'literal_word_probability_checks': sum(r['word_checks'] for r in report['literal_walk_checks']),
        'exact_count_vector_rankings': sum(r['exact_rank_checks'] for r in report['score_censuses']),
        'candidate_ancestors': sum(r['centers_examined'] for r in report['literal_realization'])}
    report['script_sha256'] = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    target = ROOT/'checks'/'verification.json'
    target.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({'status': report['status'], **report['totals']}))


if __name__ == '__main__':
    main()
