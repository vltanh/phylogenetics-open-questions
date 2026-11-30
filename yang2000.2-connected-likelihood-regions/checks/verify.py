#!/usr/bin/env python3
"""Independent exact checks; no floating logarithms and no Lean invocation.

Likelihood comparisons use rational products raised to integer data counts.
The CFN generator enumerates independent edge increments; a separate pruning
calculation enumerates ancestral states. These are finite validation examples,
not substitutes for the all-size mathematical proofs.
"""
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
    # Add a finite nonsaturated model with a real distribution tie.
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
    """Root bit and four independent edge-flip bits; edges c, a, b, outgroup."""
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


def main():
    report = {'status': 'passed; exact rational arithmetic',
              'segment': segment_checks(), 'finite_generator': generator_checks(),
              'lean_compilation_performed': False,
              'scope': 'Finite validation only; the all-size result is the mathematical/Lean draft.'}
    (ROOT/'checks/verification.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
