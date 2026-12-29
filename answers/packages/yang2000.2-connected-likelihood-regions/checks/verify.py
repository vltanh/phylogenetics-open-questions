#!/usr/bin/env python3
"""Compare exact likelihood products, ancestral pruning and edge sampling."""
from fractions import Fraction as Q
from itertools import product
from math import lcm, prod
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent.parent


def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n + 1):
            for tail in compositions(n - i, k - 1):
                yield (i,) + tail


def frequency_grid(n, k):
    return [tuple(Q(x, n) for x in c) for c in compositions(n, k)]


def integer_counts(p):
    n = lcm(*(v.denominator for v in p))
    return tuple(int(n * v) for v in p)


def likelihood(counts, q):
    return prod((v ** c for v, c in zip(q, counts)), start=Q(1))


def interpolate(p, q, t):
    return tuple((1-t)*a+t*b for a, b in zip(p, q))


def segment_checks():
    model = frequency_grid(4, 3)
    data = frequency_grid(3, 3)
    # A nonsaturated model has a tie between distinct distributions.
    models = [model, [(Q(3, 4), Q(1, 4), Q(0)),
                      (Q(1, 4), Q(3, 4), Q(0)),
                      (Q(1, 4), Q(1, 4), Q(1, 2))]]
    data += [(Q(1, 2), Q(1, 2), Q(0))]
    counts = {'finite_witnesses': 0, 'tied_datasets': 0,
              'segment_competitor_checks': 0, 'zero_support_comparisons': 0}
    for candidates in models:
        for p in data:
            scores = [likelihood(integer_counts(p), q) for q in candidates]
            best = max(scores)
            if not best:
                continue
            winners = [q for q, value in zip(candidates, scores) if value == best]
            counts['tied_datasets'] += len(winners) > 1
            for q in winners:
                counts['finite_witnesses'] += 1
                for t in [Q(0), Q(1, 3), Q(1, 2), Q(1)]:
                    pt = interpolate(p, q, t)
                    assert all(v >= 0 for v in pt) and sum(pt) == 1
                    if t > 0:
                        assert [v > 0 for v in pt] == [v > 0 for v in q]
                    cs = integer_counts(pt)
                    qscore = likelihood(cs, q)
                    assert qscore > 0
                    for r in candidates:
                        rscore = likelihood(cs, r)
                        assert qscore >= rscore
                        if t > 0 and r != q:
                            assert qscore > rscore
                        counts['segment_competitor_checks'] += 1
                        counts['zero_support_comparisons'] += rscore == 0
    assert counts['tied_datasets'] and counts['zero_support_comparisons']
    return counts


PATTERNS = list(product(range(2), repeat=3))


def cfn_independent_increments(rates, cherry):
    """Root bit and four independent edge-flip bits for edges c, a, b, outgroup."""
    other = next(i for i in range(3) if i not in cherry)
    out = {p: Q(0) for p in PATTERNS}
    for root, ec, ea, eb, eo in product(range(2), repeat=5):
        weight = Q(1, 2)
        for bit, rate in zip((ec, ea, eb, eo), rates):
            weight *= rate if bit else 1-rate
        pattern = [0]*3
        pattern[cherry[0]] = root ^ ec ^ ea
        pattern[cherry[1]] = root ^ ec ^ eb
        pattern[other] = root ^ eo
        out[tuple(pattern)] += weight
    return tuple(out[p] for p in PATTERNS)


def cfn_ancestral_pruning(rates, cherry):
    other = next(i for i in range(3) if i not in cherry)
    def transition(x, y, r):
        return r if x != y else 1-r
    out = []
    for pattern in PATTERNS:
        out.append(sum((Q(1, 2)
            * transition(root, inner, rates[0])
            * transition(inner, pattern[cherry[0]], rates[1])
            * transition(inner, pattern[cherry[1]], rates[2])
            * transition(root, pattern[other], rates[3])
            for root, inner in product(range(2), repeat=2)), start=Q(0)))
    return tuple(out)


def generator_checks():
    laws = []
    checked = 0
    for cherry in [(0, 1), (0, 2), (1, 2)]:
        for rates in product([Q(0), Q(1, 4), Q(1, 2)], repeat=4):
            q = cfn_independent_increments(rates, cherry)
            assert sum(q) == 1 and all(v >= 0 for v in q)
            assert q == cfn_ancestral_pruning(rates, cherry)
            laws.append(q)
            checked += 1
    unique = sorted(set(laws))
    # Check a model-generated winner against all other topology distributions.
    exact_comparisons = 0
    for q in unique[::max(1, len(unique)//12)]:
        counts = integer_counts(q)
        best = likelihood(counts, q)
        for r in unique:
            other = likelihood(counts, r)
            assert best >= other
            if q != r:
                assert best > other
            exact_comparisons += 1
    return {'tree_parameter_cases': checked,
            'independent_pattern_identities': checked*len(PATTERNS),
            'distinct_tree_distributions': len(unique),
            'exact_self_likelihood_comparisons': exact_comparisons}


def tie_checks():
    grid = [Q(k, 16) for k in range(-4, 5)]
    models = []
    for j, cherry in enumerate([(0, 1), (1, 2), (0, 2)]):
        model = {}
        for x in grid:
            rates = (Q(1, 4), Q(1, 4), Q(1, 2)-x, Q(1, 2))
            law = cfn_ancestral_pruning(rates, cherry)
            assert law == cfn_independent_increments(rates, cherry)
            row = [Q(0)]*4
            for (a, b, c), w in zip(PATTERNS, law):
                row[2*(a ^ b)+(b ^ c)] += w
            assert row == [(1+x)/4 if i in (0, j+1) else (1-x)/4 for i in range(4)]
            model[x] = row
        models.append(model)

    def winners(p):
        best = [max(likelihood(p, q) for q in m.values()) for m in models]
        return [j for j, value in enumerate(best) if value == max(best)]

    for j, m in enumerate(models):
        for x in [grid[0], grid[-1]]:
            assert winners(integer_counts(m[x])) == [j]
    for p in compositions(8, 4):
        for j in winners(p):
            if 2*(p[0]+p[j+1]) == sum(p):
                assert p == (2, 2, 2, 2)
    return {'center_tie': winners((1, 1, 1, 1)), 'endpoint_winners_unique': True}


def strict_checks():
    """Compute the three likelihood curves directly from binary edge transitions."""
    def reduced(x, cherry):
        other = next(i for i in range(3) if i not in cherry)
        e = (Q(1, 2), x, Q(1, 2))
        rates = (Q(1, 4),) + tuple((1-e[i])/2 for i in (*cherry, other))
        laws = cfn_ancestral_pruning(rates, cherry)
        assert laws == cfn_independent_increments(rates, cherry)
        assert sum(laws) == 1 and min(laws) > 0
        rows = [Q(0)]*4
        for (a, b, c), w in zip(PATTERNS, laws):
            rows[2*(a ^ b)+(b ^ c)] += w
        return tuple(rows)

    grid = [Q(i, 16) for i in range(-8, 9)]
    ab, bc, ac = ({x: reduced(x, u) for x in grid} for u in [(0, 1), (1, 2), (0, 2)])
    assert ab[0] == bc[0]
    for x in grid:
        assert ab[x] == tuple(v/32 for v in (9+6*x, 7+2*x, 7-2*x, 9-6*x))
        assert bc[x] == tuple(v/32 for v in (9+6*x, 7-2*x, 7+2*x, 9-6*x))
        assert ac[x] == ((10+4*x)/32, Q(6, 32), Q(6, 32), (10-4*x)/32)
        if x:
            p = integer_counts(ab[x])
            assert all(likelihood(p, ab[x]) > likelihood(p, u[y])
                       for y in grid for u in (ac, bc))
    for p in compositions(12, 4):
        g = 7*(p[0]-p[3])+3*(p[1]-p[2])
        optimum = max(likelihood(p, q) for q in ab.values())
        rival = max(likelihood(p, q) for u in (bc, ac) for q in u.values())
        if not g:
            assert optimum == likelihood(p, ab[0]) <= rival
        if optimum > rival:
            assert all(g*x > 0 for x in grid if likelihood(p, ab[x]) == optimum)
    return {'shared_row': [str(t) for t in ab[0]],
            'negative': integer_counts(ab[min(grid)]),
            'positive': integer_counts(ab[max(grid)])}


def clock_checks():
    # A stationary cyclic chain with unequal clockwise and reverse probabilities.
    b = [[Q((3, 2, 1)[(j-i) % 3], 6) for j in range(3)] for i in range(3)]
    p = [[Q(i == j) for j in range(3)] for i in range(3)]
    agreement = lambda a: sum(x*x for row in a for x in row)/3
    for _ in range(12):
        q = [[sum(b[i][k]*p[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        assert Q(1, 3) < agreement(q) < agreement(p)
        p = q
    return {'last_agreement': str(agreement(p))}


def main():
    report = {'status': 'passed', 'segment': segment_checks(),
              'finite_generator': generator_checks(),
              'ties': tie_checks(), 'strict': strict_checks(), 'clock': clock_checks()}
    (ROOT/'checks/verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
