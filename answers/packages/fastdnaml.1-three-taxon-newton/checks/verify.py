#!/usr/bin/env python3
"""Exact, standard-library-only verification of the three-taxon certificate.

All polynomial arithmetic, root counts, interval bounds, and likelihood
comparisons use fractions. This is supplementary evidence, not a Lean build.
"""
from fractions import Fraction as F
from math import comb
import json
from pathlib import Path


def trim(p):
    p = list(map(F, p))
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def add(p, q):
    return trim([(p[i] if i < len(p) else 0) +
                 (q[i] if i < len(q) else 0)
                 for i in range(max(len(p), len(q)))])


def scale(p, c):
    return trim([c*x for x in p])


def mul(p, q):
    ans = [F(0)]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            ans[i+j] += a*b
    return trim(ans)


def power(p, n):
    ans = [F(1)]
    for _ in range(n):
        ans = mul(ans, p)
    return ans


def derivative(p):
    return trim([i*p[i] for i in range(1, len(p))] or [0])


def evaluate(p, x):
    ans = F(0)
    for a in reversed(p):
        ans = ans*x+a
    return ans


def remainder(p, q):
    p = trim(p)
    while len(p) >= len(q) and p != [0]:
        t = [F(0)]*(len(p)-len(q)) + [p[-1]/q[-1]]
        p = add(p, scale(mul(t, q), -1))
    return p


def sturm(p):
    chain = [trim(p), derivative(p)]
    while chain[-1] != [0]:
        rem = scale(remainder(chain[-2], chain[-1]), -1)
        if rem == [0]:
            break
        chain.append(rem)
    return chain


def variations(values):
    signs = [(v > 0)-(v < 0) for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def root_count(p, a, b):
    assert evaluate(p, a) and evaluate(p, b)
    ch = sturm(p)
    return variations([evaluate(q, a) for q in ch])-variations([evaluate(q, b) for q in ch])


def bernstein_coefficients(p, a, b):
    # p(a+(b-a)t), followed by the power-to-Bernstein basis conversion.
    n = len(p)-1
    c = [sum(p[j]*comb(j, i)*a**(j-i)*(b-a)**i
             for j in range(i, n+1)) for i in range(n+1)]
    return [sum(c[i]*F(comb(k, i), comb(n, i)) for i in range(k+1))
            for k in range(n+1)]


def transition(i, j):
    if i == j:
        return [F(1, 4), F(1, 4), F(1, 2)]
    if i ^ j == 1:
        return [F(1, 4), F(1, 4), F(-1, 2)]
    return [F(1, 4), F(-1, 4)]


def site_polynomial(a, b, c, fixed=F(1, 6)):
    ans = [F(0)]
    for h in range(4):
        coeff = evaluate(transition(h, b), fixed)*evaluate(transition(h, c), fixed)/4
        ans = add(ans, scale(transition(h, a), coeff))
    return ans


def main():
    q1, q2, q3 = list(map(F, [21, 0, 1])), list(map(F, [667, 217, -84])), list(map(F, [133, -43]))
    ps = [site_polynomial(*p) for p in [(0, 0, 2), (0, 1, 1), (0, 2, 3)]]
    assert ps == [scale(q1, F(5, 6912)), scale(q2, F(1, 41472)), scale(q3, F(5, 41472))]
    # Actual finite-state model bridge and symmetrization.
    for i in range(4):
        row = [F(0)]
        for j in range(4):
            row = add(row, transition(i, j))
        assert row == [F(1)]
    columns = [(0, 0, 2)]*9+[(0, 1, 1)]*2+[(0, 2, 3)]*2
    balanced = [tuple(a ^ k for a in column) for k in range(4) for column in columns]
    assert len(columns) == 13 and len(balanced) == 52
    for name, cols in [("alignment_13.fasta", columns), ("alignment_52_balanced.fasta", balanced)]:
        expected = "".join(f">taxon_{t+1}\n" + "".join("AGCT"[col[t]] for col in cols) + "\n"
                           for t in range(3))
        assert Path(__file__).with_name(name).read_text() == expected
    for k in range(4):
        for pattern, expected in zip([(0, 0, 2), (0, 1, 1), (0, 2, 3)], ps):
            assert site_polynomial(*(a ^ k for a in pattern)) == expected
    assert all(sum(column[t] == a for column in balanced) == 13
               for t in range(3) for a in range(4))
    L = mul(mul(power(q1, 9), power(q2, 2)), power(q3, 2))
    N = list(map(F, [3780, -62727, 229356, -225533, 43344]))
    factor = scale(mul(mul(power(q1, 8), q2), q3), 2)
    assert derivative(L) == mul(factor, N)
    assert all(min(bernstein_coefficients(q, F(0), F(1))) > 0 for q in [q1, q2, q3])
    brackets = [(F(83, 1000), F(21, 250)), (F(3, 10), F(31, 100)),
                (F(17, 20), F(43, 50)), (F(3), F(4))]
    signs = []
    for a, b in brackets:
        assert root_count(N, a, b) == 1
        signs.append([str(evaluate(N, a)), str(evaluate(N, b))])
    assert root_count(N, F(0), F(1)) == 3
    assert root_count(N, F(0), F(4)) == 4
    for a, b in (brackets[0], brackets[2]):
        assert evaluate(N, a) > 0 > evaluate(N, b)
        assert max(bernstein_coefficients(derivative(N), a, b)) < 0
    a, b = brackets[0]
    assert min(bernstein_coefficients(derivative(q1), a, b)) > 0
    assert min(bernstein_coefficients(derivative(q2), a, b)) > 0
    assert max(bernstein_coefficients(derivative(q3), a, b)) < 0
    upper = evaluate(q1, b)**9*evaluate(q2, b)**2*evaluate(q3, a)**2
    comparison = evaluate(L, F(17, 20))
    assert F(1001, 1000)*upper < comparison
    print(json.dumps({"status": "passed", "arithmetic": "exact rational",
                      "alignment_sites": 13, "balanced_alignment_sites": 52,
                      "actual_likelihood_degree": len(L)-1,
                      "stationary_roots_in_0_1": 3,
                      "root_brackets": [[str(a), str(b)] for a, b in brackets],
                      "numerator_endpoint_values": signs,
                      "certified_likelihood_ratio_lower_bound": "1001/1000",
                      "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
