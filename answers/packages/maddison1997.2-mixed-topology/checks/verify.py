"""Cross-check via projected laws, linear inversion and explicit panel products."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path
import json

from mixed import infer, law, tree, taxa, trees, rates


def distribution(t, pars, steps):
    result = defaultdict(Q)
    hist = law(t, pars, steps)
    d, q, h = pars
    assert sum(x*k[1] for k, x in hist.items()) == d
    assert sum(x*k[2] for k, x in hist.items()) == h*steps
    for (gene, _, _, _), weight in hist.items():
        assert taxa(gene) == taxa(t)
        result[gene] += weight
    assert sum(result.values()) == 1
    return result


def lca(t, group):
    depth = 0
    while not isinstance(t, str):
        children = [c for c in t if group <= taxa(c)]
        if not children:
            break
        t, = children
        depth += 1
    return depth


def pair(g):
    a, b, c = g
    return tuple(sorted((a, b)))+(c,)


def span(t, i):
    return lca(t, set(i[:2])) - lca(t, set(i))


def triples(labels):
    return sorted({pair(k) for k in permutations(labels, 3)})


def observed(dist, indices):
    return [sum(p for g, p in dist.items() if span(g, i)) - Q(1, 3) for i in indices]


def outside(labels, indices):
    n = len(labels)
    rows = []
    for i in indices:
        row = [Q(0)]*len(indices)
        for k, d in product(range(3), labels-set(i)):
            j = pair(i[:k]+(d,)+i[k+1:])
            row[indices.index(j)] += Q(1, n*(n-1))
        assert sum(row) == Q(3*(n-3), n*(n-1))
        rows.append(row)
    return rows


def solve(matrix, rhs):
    rows = [r+[b] for r, b in zip(matrix, rhs)]
    for k, row in enumerate(rows):
        assert row[k]
        rows[k] = [x/row[k] for x in row]
        for j, current in enumerate(rows):
            if j != k:
                rows[j] = [x-current[k]*v for x, v in zip(current, rows[k])]
    return [row[-1] for row in rows]


def test_pulse(t, pars):
    labels = taxa(t)
    n = len(labels)
    indices = triples(labels)
    d, q, h = pars
    obs = [observed(distribution(t, pars, s), indices) for s in range(3)]
    baseline, first, second = obs
    for x, i in zip(baseline, indices):
        m = max(span(t, pair(j)) for j in permutations(i))
        assert x == (1-3*d/4)*(1-q**m)*(Q(2, 3) if span(t, i) else -Q(1, 3))
    M = outside(labels, indices)
    def drift(x, j):
        return sum(a*b for a, b in zip(M[j], x)) - 3*x[j]/n
    k = max(range(len(first)), key=lambda j: abs(first[j]))
    estimate = (second[k]-first[k])/drift(first, k)
    assert estimate == h
    for a, b in zip(obs, obs[1:]):
        assert [x+h*drift(a, j) for j, x in enumerate(a)] == b
        delta = 1-3*h/n-h*sum(M[0])
        assert max(map(abs, b)) >= delta*max(map(abs, a))
    B = [[v*estimate+(i == j)*(1-3*estimate/n) for j, v in enumerate(row)]
         for i, row in enumerate(M)]
    recovered = solve(B, first)
    assert baseline == recovered
    candidates = [s for s in trees(labels) if all(bool(span(s, i)) == (x > 0)
                  for i, x in zip(indices, recovered))]
    assert candidates == [t]
    A = {span(t, i): 3*x/2 for i, x in zip(indices, recovered) if x > 0}
    if 2 in A:
        r = A[2]/A[1]-1
        assert r == q and 4*(1-A[1]/(1-r))/3 == d


def boundary():
    a = rates([0, '1/2', '7/8'])
    b = rates(['1/2', '1/5', '7/8'])
    triple = tree(('A', ('B', 'C')))
    t = tree((('A', 'B'), ('C', 'D')))
    cross = tree((('A', 'C'), ('B', 'D')))
    for s in range(4):
        assert distribution(triple, a, s) == distribution(triple, b, s)
        x, y = distribution(t, a, s), distribution(t, b, s)
        ix = triples(taxa(t))
        assert observed(x, ix) == observed(y, ix)
        assert x[cross] != y[cross]
        diff = []
        for pars, p in [(a, x), (b, y)]:
            d, q, h = pars
            initial = (1-7*d/8)*q**2/9 + d/8
            diff.append(p[cross]-(1-h)**s*initial)
            assert distribution(t, pars, 0)[cross] == initial
        assert diff[0] == diff[1]


def example():
    data = json.loads(Path(__file__).with_name('example.json').read_text())
    joint, marginal, parameters, latent = infer(**data)
    t = tree((('A', 'B'), ('C', 'D')))
    crossed = tree((('A', 'C'), ('B', 'D')))
    pars = rates(['1/3', '2/5', '1/5'])
    assert max(joint, key=joint.get) == (t, pars)
    assert max(marginal, key=marginal.get) == t
    assert max(parameters, key=parameters.get) == pars
    result = [marginal[t], joint[t, pars], *latent[2, crossed]]
    assert [round(x*10**6) for x in result] == [
        970791, 343187, 564487, 597482, 720004, 45655]
    print("Synthetic example", [round(float(x), 6) for x in result])


def direct_product():
    genes = trees(frozenset('ABC'))
    grid = [(1, (Q(0), Q(2, 3), Q(0))), (3, (Q(1, 4), Q(1, 3), Q(1, 2)))]
    joint, _, _, marks = infer([(1, genes[:1]), (2, genes[1:2])], grid)
    weights = defaultdict(Q)
    moments = [Q(0)]*4
    for t, (w, pars) in product(genes, grid):
        families = [law(t, pars, j) for j in (1, 2)]
        for ((g, d, m, e), x), ((f, *_), y) in product(*(z.items() for z in families)):
            if g == genes[0] and f == genes[1]:
                weights[t, pars] += w*x*y
                for i, z in enumerate([d, m, e, int(d*m*e > 0)]):
                    moments[i] += w*x*y*z
    total = sum(weights.values())
    assert {k: v/total for k, v in weights.items()} == joint
    assert tuple(v/total for v in moments) == marks[1, genes[0]]


def risk():
    a, b = (Q(3, 5), Q(4, 5)), (Q(5, 13), Q(12, 13))
    rho = sum(x*y for x, y in zip(a, b))
    assert rho < 1
    for s in range(9):
        mass = Q(0)
        for sample in product(range(2), repeat=s):
            x, y = (prod(p[k] for k in sample) for p in (a, b))
            if 3*x <= 2*y:
                mass += x*x
        assert mass <= Q(2, 3)*rho**s


if __name__ == '__main__':
    for t in [('A', ('B', 'C')), (('A', 'B'), ('C', 'D')),
              ('A', ('B', ('C', 'D'))), ('A', ('B', ('C', ('D', 'E'))))]:
        for pars in [(0, '1/2', 0), (1, '3/4', '9/10'), ('1/3', '2/5', '1/5')]:
            test_pulse(tree(t), rates(pars))
    boundary()
    direct_product()
    risk()
    example()
    print("Mixed-event projections, rates, posterior and risk passed.")
