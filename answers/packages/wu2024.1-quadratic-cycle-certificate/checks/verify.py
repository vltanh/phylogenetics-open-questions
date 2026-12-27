#!/usr/bin/env python3
"""Exact checks of the singleton certificate and repeated-sample invariants."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from cycle_certificate import Table, check, dump_table, extracted, forward, load_table, residuals
from independent_coalescent import network_cf

C = Counter()


def verify_model(g, z, independent=False):
    T = forward(g, z)
    ans = check(T)
    assert ans["accepted"], ans
    gg = F(ans["gamma"])
    zz = list(map(F, ans["edge_survival"]))
    assert 0 < gg < 1 and all(0 < x <= 1 for x in zz)
    assert forward(gg, zz).rows == T.rows
    C["model_instances"] += 1
    C["raw_CF_coordinates"] += 3 * len(T.rows)
    C["polynomial_equations"] += sum(1 for _ in residuals(T))
    active = [i for i in range(1, len(z) - 1) if z[i] < 1]
    if active:
        assert gg == g and zz == list(z)
        L, R, ell, rho, gap = extracted(T)
        assert all(ell[i] / gap[i] == g for i in active)
        C["identifiable_instances"] += 1
    else:
        C["collapsed_instances"] += 1
        lo, hi = map(F, ans["gamma_open_interval"])
        for weight in [F(1, 7), F(1, 3), F(2, 3), F(6, 7)]:
            candidate = (1 - weight) * lo + weight * hi
            edges = [1 - lo / candidate] + [F(1)] * (len(z) - 2) + [1 - (1 - hi) / (1 - candidate)]
            assert forward(candidate, edges).rows == T.rows
            C["fiber_witnesses"] += 1
    assert all(sum(v) == 1 and all(x > 0 for x in v) for v in T.rows.values())
    if independent:
        for q, cf in T.rows.items():
            assert network_cf(g, list(z), q) == cf, (g, z, q, network_cf(g, list(z), q), cf)
            C["independent_coalescent_quartets"] += 1
    return T


grid = [F(1, 3), F(2, 3), F(1)]
for n in range(1, 4):
    for g in [F(1, 4), F(1, 2), F(3, 4)]:
        for z in product(grid, repeat=n + 2):
            verify_model(g, z, independent=(n <= 2))

rng = random.Random(20261130)
for n in [4, 5, 8, 12]:
    for sample in range(5):
        z = [F(rng.randrange(1, 10), 10) for _ in range(n + 2)]
        if sample == 0:
            z[1:-1] = [F(1)] * n
        if sample == 1:
            z[1:-2] = [F(1)] * (n - 1)  # the only usable pivot is the last internal edge
        verify_model(F(2, 5), z, independent=(n <= 5))

# A strictly positive normalized CF table satisfying every polynomial equation
# can still be outside the stochastic image. Its identified first edge is -1/5.
bad = forward(F(1, 2), [F(-1, 5), F(9, 10), F(9, 10)])
assert all(sum(v) == 1 and all(x > 0 for x in v) for v in bad.rows.values())
assert not any(x for _, x in residuals(bad))
assert not check(bad)["accepted"]
C["positive_algebraic_nonrealizable_examples"] += 1

# Exact single-row perturbations preserve normalization but violate the full
# model certificate.
T = forward(F(2, 5), [F(2, 3)] * 6)
for q in T.rows:
    for shift in [F(1, 101), F(-1, 101)]:
        rows = dict(T.rows)
        a, b, c = rows[q]
        rows[q] = (a + shift, b - shift, c)
        altered = Table(T.labels, rows)
        assert not check(altered)["accepted"], q
        C["rejected_normalized_mutations"] += 1

# Invalid domains at isolated identifiable parameters.
for g, z in [(F(0), [F(1, 2)] * 3), (F(1), [F(1, 2)] * 3),
             (F(1, 2), [F(0), F(1, 2), F(1, 2)]),
             (F(1, 2), [F(1, 2), F(0), F(1, 2)]),
             (F(1, 2), [F(1, 2), F(3, 2), F(1, 2)])]:
    assert not check(forward(g, z))["accepted"]
    C["rejected_domain_boundaries"] += 1

# Input contract and roundtrip.
obj = dump_table(forward(F(2, 5), [F(1), F(3, 4), F(2, 3)]))
assert dump_table(load_table(obj)) == obj
for kind in ["missing", "duplicate", "float", "reordered"]:
    corrupt = json.loads(json.dumps(obj))
    if kind == "missing": corrupt["quartets"].pop()
    if kind == "duplicate": corrupt["quartets"].append(corrupt["quartets"][0])
    if kind == "float": corrupt["quartets"][0]["cf"][0] = 0.25
    if kind == "reordered": corrupt["quartets"][0]["taxa"].reverse()
    try:
        load_table(corrupt)
    except ValueError:
        C["input_rejections"] += 1
    else:
        raise AssertionError(kind)

def check_multiple():
    from cycle_certificate import quartet_polynomials, invariant_basis, paired_contrasts
    from math import prod

    def evaluate(poly, values):
        return sum(v * prod(values[k] for k in u) for u, v in poly.items())

    def run(blocks, d):
        polynomials = quartet_polynomials(blocks)
        basis = list(invariant_basis(polynomials, d))
        assert basis
        C["basis_vectors_degree_" + str(d)] += len(basis)
        # Independent coefficient rank modulo a prime bounds the rational rank below.
        from itertools import combinations_with_replacement
        p = 1000003
        pivots = {}
        dependent = 0
        for j in range(d + 1):
            for term in combinations_with_replacement(polynomials, j):
                col = {(): 1}
                for obs in term:
                    vec = {}
                    for a, x in col.items():
                        for b, y in polynomials[obs].items():
                            key = tuple(sorted(a + b))
                            w = y.numerator * pow(y.denominator, -1, p)
                            vec[key] = (vec.get(key, 0) + x*w) % p
                    col = {k: v for k, v in vec.items() if v}
                while col:
                    row = max(col)
                    if row not in pivots:
                        pivots[row] = col
                        break
                    coeff = col[row] * pow(pivots[row][row], -1, p)
                    for k, y in pivots[row].items():
                        value = (col.get(k, 0) - coeff*y) % p
                        if value:
                            col[k] = value
                        else:
                            col.pop(k, None)
                else:
                    dependent += 1
        assert dependent == len(basis)
        # Expand each relation directly over the rationals.
        leading = set()
        order = {k: i for i, k in enumerate(polynomials)}
        for relation in basis:
            last = max(relation, key=lambda t: (len(t), tuple(order[k] for k in t)))
            assert last not in leading and relation[last] == 1
            leading.add(last)
            terms = Counter()
            for term, c in relation.items():
                for args in product(*(polynomials[o].items() for o in term)):
                    power = tuple(sorted(x for mon, _ in args for x in mon))
                    terms[power] += c * prod(y for _, y in args)
            assert not any(terms.values())
        return polynomials

    labels = ('a', 'b', 'c', 'd')
    pairs = run((('h', 'H'),) + labels, 2)
    run(('h', ('a', 'A'), 'b', 'c', 'd'), 1)
    for z in ([F(1, 2), F(2, 3), F(1, 5)], [F(1), F(1), F(1)],
              [F(1, 3), F(1), F(2, 3), F(1, 2), F(5, 7)]):
        n = len(z)
        names = tuple('abcdef'[:n+1])
        polynomials = pairs if n == 3 else quartet_polynomials((('h', 'H'),) + names)
        g, s, u, v = F(3, 7), F(5, 6), F(1, 4), F(3, 4)
        values = dict(g=g, s0=s, u=u, v=v)
        values.update({'z' + str(i): x for i, x in enumerate(z)})
        obs = {k: evaluate(a, values) for k, a in polynomials.items()}
        T = forward(g, z)
        for q, row in T.rows.items():
            qq = tuple((('h',) + names)[i] for i in q)
            assert tuple(obs[qq, k] for k in range(3)) == row
        M = {}
        for i, j in combinations(range(n + 1), 2):
            q = ('h', 'H', names[i], names[j])
            assert obs[q, 1] == obs[q, 2]
            M[i, j] = 3 * obs[q, 1]
            assert M[i, j] == s*(g**2*u*prod(z[:i]) + (1-g)**2*v*prod(z[j:])
                                     + g*(1-g)*(3-prod(z[i:j])))
            C["paired_rows"] += 1
        contrasts = list(paired_contrasts(T, M))
        assert all(delta == s * weight for _, delta, weight in contrasts)
        L, R, _, _, _ = extracted(T)
        for (i, j, k, l), delta, weight in contrasts:
            if not weight:
                continue
            assert delta / weight == s
            if i == 0 and l == n:
                assert ((M[0,k]-M[j,k])/(s*L[0,j]) - (1-g)*prod(z[j:k]))/g == u
                assert ((M[j,n]-M[j,k])/(s*R[k,n]) - g*prod(z[j:k]))/(1-g) == v
            C["paired_pivots"] += 1
    assert C["paired_pivots"]
    clades = ((('h', 'H'), 'r'), ('a', 'A'), 'b', 'c', 'd')
    polynomials = quartet_polynomials(clades)
    x = {var: F(2, 3) for poly in polynomials.values() for key in poly for var in key}
    x.update(g=F(1,3), s0L=F(1,4), s1=F(1,6))
    # A triple sharing a clade resolves on its inner edge or is exchangeable above it.
    assert evaluate(polynomials[('h','H','r','b'), 1], x) == x['s0L']/3
    # Both pairs must survive until the independent routing at the hybrid.
    g = x['g']
    expected = x['s0L'] * x['s0'] * x['s1'] * (
        g**2*x['u'] + (1-g)**2*x['v']*x['z0']*x['z1']*x['z2'] + 2*g*(1-g))
    assert 3 * evaluate(polynomials[('h','H','a','A'), 1], x) == expected


check_multiple()

(ROOT / "checks" / "example_8_cycle.json").write_text(json.dumps(dump_table(
    forward(F(2, 5), [F(4, 5), F(1), F(3, 4), F(1), F(2, 3), F(3, 5)])), indent=2) + "\n")
(ROOT / "checks" / "results.json").write_text(json.dumps(dict(C), indent=2) + "\n")
print(json.dumps(dict(C), indent=2))
