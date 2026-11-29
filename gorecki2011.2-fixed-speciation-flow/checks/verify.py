#!/usr/bin/env python3
"""Independent exact checks against literal DLS embeddings, not the flow relaxation."""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
import json
from math import prod
from pathlib import Path
import random

from solve import (Instance, solve_fixed, optimize, poisson_marginals, verify_certificate,
                   verify_fixed_certificate)


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


@lru_cache(None)
def shapes(n):
    if n == 1:
        return (None,)
    return tuple((a, b) for k in range(1, n) for a in shapes(k) for b in shapes(n-k))


def labeled(shape, labels):
    it = iter(labels)
    def rec(t):
        return next(it) if t is None else [rec(t[0]), rec(t[1])]
    return rec(shape)


def weak_compositions(total, length):
    if length == 1:
        yield (total,)
    else:
        for x in range(total + 1):
            for rest in weak_compositions(total-x, length-1):
                yield (x,) + rest


def brute_source(I):
    """Try every internal-node image, then every permissible DLS event type.

    An event is a speciation exactly when the two child lineages enter the
    opposite species daughter branches. No interval or flow predicate is used.
    """
    G, S = I.gene, I.species
    def ancestors(v):
        out = {v}
        while S.parent[v] >= 0:
            v = S.parent[v]
            out.add(v)
        return out
    ancestors_s = [ancestors(v) for v in range(S.size)]
    leaves = {S.label[v]: v for v in S.leaves}
    initial = [leaves[G.label[v]] if v in G.leaves else -1 for v in range(G.size)]
    by_sigma = defaultdict(set)
    witnesses = {}
    for images in product(range(S.size), repeat=len(G.internal)):
        f = initial[:]
        for g, s in zip(G.internal, images):
            f[g] = s
        if any(f[G.parent[v]] not in ancestors_s[f[v]] for v in range(1, G.size)):
            continue
        available = []
        for g in G.internal:
            if not S.children[f[g]]:
                continue
            a, b = S.children[f[g]]
            x, y = (f[c] for c in G.children[g])
            if ((a in ancestors_s[x] and b in ancestors_s[y]) or
                    (b in ancestors_s[x] and a in ancestors_s[y])):
                available.append(g)
        for sigma in subsets(available):
            counts = [0] * S.size
            for g in G.internal:
                if g not in sigma:
                    counts[f[g]] += 1
            key = tuple(counts)
            by_sigma[sigma].add(key)
            witnesses[sigma, key] = f[:]
    return by_sigma, witnesses


def score(counts, marginals):
    return prod((prod(row[:d], start=Fraction(1)) for row, d in zip(marginals, counts)),
                start=Fraction(1))


def original_dp1(I, by_sigma, marginals):
    """Literal source DP1, with Acc computed from its exact existential definition."""
    G, S = I.gene, I.species
    n = len(G.internal)
    acc = {s: set() for s in S.internal}
    phi = [sum(S.above(s, I.mu[g]) for g in G.internal) for s in range(S.size)]
    for sigma, collection in by_sigma.items():
        spec = [sum(I.mu[g] == s for g in sigma) for s in range(S.size)]
        for counts in collection:
            kappa = [sum(counts[t] + spec[t] for t in range(S.size) if S.above(s, t))
                     for s in range(S.size)]
            for s in S.internal:
                a, b = S.children[s]
                acc[s].add((spec[s], kappa[a], kappa[b]))
    dp = [{} for _ in range(S.size)]
    for s in reversed(range(S.size)):
        if s in S.leaves:
            for k in range(phi[s] + 1):
                c = [0] * S.size
                c[s] = k
                dp[s][k] = (score(c, marginals), tuple(c))
        else:
            a, b = S.children[s]
            for sig, k1, k2 in acc[s]:
                if k1 not in dp[a] or k2 not in dp[b]:
                    continue
                for d in range(phi[s] - k1 - k2 - sig + 1):
                    k = k1 + k2 + sig + d
                    c = [x + y for x, y in zip(dp[a][k1][1], dp[b][k2][1])]
                    c[s] = d
                    value = score(c, marginals)
                    if k not in dp[s] or value > dp[s][k][0]:
                        dp[s][k] = (value, tuple(c))
    return dp[0][n]


def run():
    rng = random.Random(20110215)
    cases = []
    for n in range(1, 5):
        for shape in shapes(n):
            for labels in product('ab', repeat=n):
                cases.append((labeled(shape, labels), ['a', 'b']))
    for n in range(2, 5):
        for shape in shapes(n):
            for labels in product('abc', repeat=n):
                cases.append((labeled(shape, labels), [['a', 'b'], 'c']))
    for _ in range(30):
        n = rng.choice([5, 6])
        cases.append((labeled(rng.choice(shapes(n)), [rng.choice('abc') for _ in range(n)]),
                      ['a', ['b', 'c']]))
    stats = dict(instances=0, event_choices=0, interval_assignments=0,
                 count_queries=0, hall_certificates=0, dual_certificates=0,
                 objective_comparisons=0, normalization_swaps=0)
    for case_number, (gene, species) in enumerate(cases):
        I = Instance(gene, species)
        G, S = I.gene, I.species
        exact, witnesses = brute_source(I)
        stats['instances'] += 1
        n = len(G.internal)
        means = [Fraction((case_number + 3*s) % 7, (s % 3) + 1) for s in range(S.size)]
        marginals = poisson_marginals(I, means)
        if case_number % 5 == 0:
            # A second, non-Poisson log-concave count law; equal marginal ratios included.
            marginals = [sorted([Fraction(rng.randrange(1, 8), rng.randrange(1, 5))
                                 for _ in range(n)], reverse=True) for _ in range(S.size)]
        for selected in subsets(I.candidates):
            sigma = set(selected)
            dups, domains = I.domains(sigma)
            stats['event_choices'] += 1
            if n <= 4:
                for values in product(*(domains[g] for g in dups)):
                    f = I.mu[:]
                    for g, s in zip(dups, values):
                        f[g] = s
                    h, swaps = I.normalize(sigma, f)
                    assert swaps <= len(dups)
                    counts = tuple(I.counts(sigma, h))
                    assert counts in exact[selected]
                    stats['interval_assignments'] += 1
                    stats['normalization_swaps'] += swaps
            if case_number % 13 == 0 and n <= 4:
                queries = list(weak_compositions(len(dups), S.size))
            else:
                queries = list(exact[selected])
                for _ in range(2):
                    c = [0] * S.size
                    for _ in dups:
                        c[rng.randrange(S.size)] += 1
                    queries.append(tuple(c))
            for counts in queries:
                result = solve_fixed(I, sigma, counts=list(counts))
                assert result['feasible'] == (counts in exact[selected]), (gene, species, selected, counts)
                stats['count_queries'] += 1
                if result['feasible']:
                    assert verify_certificate(result['certificate'])
                    assert verify_fixed_certificate(I, result, counts=list(counts))
                    assert tuple(result['counts']) == counts
                    stats['dual_certificates'] += 1
                else:
                    subset = result['genes']
                    neighbors = {s for g in subset for s in domains[g]}
                    assert set(result['species']) == neighbors
                    assert len(subset) > sum(counts[s] for s in neighbors)
                    stats['hall_certificates'] += 1
            weighted = solve_fixed(I, sigma, marginals=marginals)
            best = max(score(c, marginals) for c in exact[selected])
            assert (weighted['score'] if weighted['feasible'] else 0) == best
            stats['objective_comparisons'] += 1
            if weighted['feasible']:
                assert tuple(weighted['counts']) in exact[selected]
                assert verify_fixed_certificate(I, weighted, marginals=marginals)
                if weighted['positive_score_feasible']:
                    assert verify_certificate(weighted['certificate'])
                    stats['dual_certificates'] += 1
        global_result = optimize(I, marginals)
        global_best = max(score(c, marginals) for collection in exact.values() for c in collection)
        assert global_result['score'] == global_best
        assert tuple(global_result['counts']) in exact[tuple(global_result['sigma'])]
        stats['objective_comparisons'] += 1
    # The paper's local acceptable-triple example has exactly these seven pairs
    # of (number of chosen speciations, number of internal nodes below species a).
    I = Instance([['a', 'b'], [['a', ['a', 'a']], 'b']], ['a', 'b'])
    exact, _ = brute_source(I)
    triples = {(len(sigma), c[1], c[2]) for sigma, cs in exact.items() for c in cs}
    assert triples == {(2,2,0),(1,2,0),(1,1,0),(1,0,0),(0,2,0),(0,1,0),(0,0,0)}
    stats['source_acceptable_triple_example'] = 'all seven triples reproduced exactly'
    hard = json.loads(Path(__file__).with_name('hard_instance.json').read_text())
    I = Instance(hard['gene'], hard['species'])
    exact, _ = brute_source(I)
    q = poisson_marginals(I, hard['means'])
    upper, impossible = original_dp1(I, exact, q)
    best = max(score(c, q) for collection in exact.values() for c in collection)
    result = optimize(I, q, certificates=True)
    assert upper == Fraction(hard['dp1_upper']) == Fraction(729, 16)
    assert best == result['score'] == Fraction(hard['exact_optimum']) == Fraction(2187, 64)
    assert impossible == tuple(hard['unrealizable_dp_counts'])
    assert all(impossible not in collection for collection in exact.values())
    assert all(verify_fixed_certificate(I, r, marginals=q)
               for r in result['event_certificates'] if r['feasible'])
    assert not solve_fixed(I, set(), counts=[Fraction(7,2),Fraction(7,2),0,0,0])['feasible']
    stats['hard_instance'] = {'source_dp1': str(upper), 'exact_optimum': str(best),
                              'gap': str(upper/best), 'event_choices': result['event_choices']}
    stats['status'] = 'passed'
    output = Path(__file__).with_name('verification.json')
    output.write_text(json.dumps(stats, indent=2) + '\n')
    print(json.dumps(stats, indent=2))


if __name__ == '__main__':
    run()
