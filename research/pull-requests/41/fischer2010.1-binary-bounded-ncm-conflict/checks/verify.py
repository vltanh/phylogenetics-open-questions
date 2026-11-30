#!/usr/bin/env python3
"""Exact checks independent of Lean. No floating-point optimization or compiler use.

This script constructs actual graph topologies, exhausts their binary ancestral
assignments and box vertices, and recomputes the polynomial certificates from
integer mutation counts. All arithmetic is rational.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PATTERNS = ((0, 1), (0, 3), (1, 3), (2, 3))
PAIRS = tuple(combinations(range(5), 2))
MATCHINGS = [(a, b) for i, a in enumerate(PAIRS) for b in PAIRS[i + 1:]
             if set(a).isdisjoint(b)]


def all_graphs():
    for a, b in MATCHINGS:
        e, = set(range(5)) - set(a) - set(b)
        yield (a, b), tuple([(x, 5) for x in a] + [(x, 6) for x in b] +
                           [(e, 7), (5, 7), (6, 7)])
    for a in PAIRS:
        yield (a,), tuple([(x, 5) for x in a] + [(x, 7) for x in range(5) if x not in a] +
                         [(5, 7)])
    yield (), tuple((x, 7) for x in range(5))


def extensions(edges, ones):
    internal = sorted({v for e in edges for v in e} - set(range(5)))
    for bits in product((0, 1), repeat=len(internal)):
        state = dict(zip(internal, bits))
        state.update({i: int(i in ones) for i in range(5)})
        yield tuple(state[a] != state[b] for a, b in edges)


def graph_values(edges, ones, u):
    ext = list(extensions(edges, ones))
    score = min(map(sum, ext))
    best = F(0)
    for mask in range(1 << len(edges)):
        total = F(0)
        for ds in ext:
            if any(d and not (mask >> i & 1) for i, d in enumerate(ds)):
                continue
            changed = sum(ds)
            total += u ** changed * (1 - u) ** (mask.bit_count() - changed) / 2
        best = max(best, total)
    return score, best


def polynomial(ones, mask):
    # The full binary skeleton with leaf order a,b,c,d,e.
    edges = ((0, 5), (1, 5), (2, 6), (3, 6), (4, 7), (5, 7), (6, 7))
    coeff = [F(0)] * 8
    for ds in extensions(edges, ones):
        if any(d and not (mask >> i & 1) for i, d in enumerate(ds)):
            continue
        changed = sum(ds)
        unchanged = mask.bit_count() - changed
        for k in range(unchanged + 1):
            coeff[changed + k] += F((-1) ** k * comb(unchanged, k), 2)
    assert coeff[6:] == [0, 0], 'Unexpected polynomial degree'
    return coeff[:6]


def bernstein(ones, mask, degree):
    coeff = [-x for x in polynomial(ones, mask)]
    coeff[degree] += F(1, 2)
    # Substitute u=t/2, then use t^k = sum_{i=k}^5 C(i,k)/C(5,k) B_i^5(t).
    coeff = [x / (2 ** k) for k, x in enumerate(coeff)]
    return [sum(coeff[k] * F(comb(i, k), comb(5, k)) for k in range(i + 1)) *
            comb(5, i) for i in range(6)]


def verify_certificates():
    saved = json.loads((ROOT / 'checks/certificates.json').read_text())
    lean = (ROOT / 'lean/BinaryNCM/Certificates.lean').read_text()
    count = 0
    unique = {}
    for name, ones, degree in [('cherry', (0, 1), 1), ('cross', (0, 2), 2)]:
        match = re.search(r'def ' + name + r'Coefficients.*?\n\n', lean, re.S)
        assert match
        rows = re.findall(r'!\[([^\[\]]+)\]', match.group())
        source_rows = [[F(z.replace('(', '').replace(')', '').replace(' ', ''))
                        for z in row.split(',')] for row in rows]
        assert len(source_rows) == 128
        recomputed = []
        for mask in range(128):
            row = bernstein(ones, mask, degree)
            assert all(x >= 0 for x in row)
            assert row == list(map(F, saved[name][mask])) == source_rows[mask]
            recomputed.append(tuple(row))
            count += 1
        unique[name] = len(set(recomputed))
    return count, unique


def verify_graphs(u, B):
    graphs = list(all_graphs())
    assert len(graphs) == 26
    # Graph structure is checked directly, independently of the Lean topology encoding.
    keys = set()
    for cherries, edges in graphs:
        nodes = {v for e in edges for v in e}
        deg = Counter(v for e in edges for v in e)
        assert len(edges) + 1 == len(nodes)
        assert all(deg[i] == 1 for i in range(5))
        assert all(deg[i] >= 3 for i in nodes if i >= 5)
        reachable = {0}
        while True:
            new = reachable | {b for a, b in edges if a in reachable} | {a for a, b in edges if b in reachable}
            if new == reachable:
                break
            reachable = new
        assert reachable == nodes
        assert cherries not in keys
        keys.add(cherries)
    weights = (B + 1, B, B, 1)
    rows = []
    for cherries, edges in graphs:
        vals = [graph_values(edges, c, u) for c in PATTERNS]
        score = sum(w * s for w, (s, _) in zip(weights, vals))
        likelihood = F(1)
        for w, (_, p) in zip(weights, vals):
            likelihood *= p ** w
        rows.append((cherries, score, likelihood, [p for _, p in vals]))
    mp = min(row[1] for row in rows)
    ml = max(row[2] for row in rows)
    assert [i for i, r in enumerate(rows) if r[1] == mp] == [0]
    assert [i for i, r in enumerate(rows) if r[2] == ml] == [1]
    assert mp == 5 * B + 2 and rows[1][1] == 5 * B + 3
    ratio = rows[1][2] / rows[0][2]
    assert ratio == u * (2 * (1 - u) ** 2) ** (2 * B + 1) > 1
    assert rows[0][3] == [u / 2, u**2 / 2, u**2 / 2, u / 2]
    q = u**2 * (1-u)**2
    assert rows[1][3] == [u / 2, q, q, q]
    return {'topologies': len(graphs), 'sites': sum(weights), 'cap': str(u),
            'unique_MP_index': 0, 'unique_ML_index': 1,
            'MP_score': mp, 'ML_score': rows[1][1], 'likelihood_ratio': str(ratio),
            'note': 'Unique ML is an independent finite check, not a target of the general Lean draft.'}


def main():
    certificates, unique = verify_certificates()
    finite = [verify_graphs(F(1, 8), 2), verify_graphs(F(1, 4), 6)]
    report = {'arithmetic': 'exact rational', 'bernstein_identities': certificates,
              'distinct_certificates': unique, 'finite_witnesses': finite,
              'lean_compilation': 'not run (requested draft workflow)',
              'kernel_axiom_audit': 'not run', 'palomar_comparator': 'not run'}
    (ROOT / 'checks/verification.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
