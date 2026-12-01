#!/usr/bin/env python3
"""Independent finite checks, including exact probabilities, not sampling tests."""
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path
from random import Random
import json
from ppm_sampler import Instance, submasks


def brute(instance, factors=None):
    a = instance.base if factors is None else factors
    result = []
    for parents in product(*(range(c) for c in range(1, instance.N))):
        masks = [0] * instance.N
        for c, p in enumerate(parents, 1):
            masks[p] |= 1 << (c-1)
        if all(a[v][masks[v]] for v in range(instance.N)):
            result.append(tuple(parents))
    return result


def exact_path_probabilities(instance, a, dp):
    out = {}
    def rec(v, remaining, parent, mass):
        if v == instance.N:
            assert not remaining
            out[tuple(parent)] = out.get(tuple(parent), Q(0)) + mass
            return
        for c in submasks(remaining):
            z = a[v][c] * dp[v+1][remaining ^ c]
            if z:
                nxt = parent[:]
                for b in range(instance.n):
                    if c & (1 << b):
                        nxt[b] = v
                rec(v+1, remaining ^ c, nxt, mass*Q(z, dp[v][remaining]))
    if dp[0][instance.full]:
        rec(0, instance.full, [-1]*instance.n, Q(1))
    return out


def generate(rng, N, m):
    # A random rooted tree and exact clone abundances generate feasible data.
    p = [None] + [rng.randrange(c) for c in range(1, N)]
    f = [[Q(0) for _ in range(m)] for _ in range(N)]
    for s in range(m):
        w = [rng.randint(1, 15) for _ in range(N)]
        total = sum(w) + rng.randrange(10)
        for v in range(N):
            u = v
            while u is not None:
                f[u][s] += Q(w[v], total)
                u = p[u]
    return f


def check_instance(instance, counters, rng):
    a = instance.base
    expected = brute(instance, a)
    fast = instance.count_fast(a)
    dp = instance.suffix_table(a)
    assert fast == dp[0][instance.full] == len(expected)
    probs = exact_path_probabilities(instance, a, dp)
    assert set(probs) == set(expected)
    assert all(p == Q(1, len(expected)) for p in probs.values())
    counters['instances'] += 1
    counters['exact_tree_probabilities'] += len(probs)
    if expected:
        assert sum(probs.values()) == 1
        for _ in range(3):
            assert instance.validate(instance.sample_suffix(rng, table=dp))
        if instance.N <= 5:
            assert instance.validate(instance.sample_fast(rng))
            marg = instance.edge_marginals()
            for c in range(1, instance.N):
                assert sum(marg[instance.order[p],instance.order[c]] for p in range(c)) == 1
                for p in range(c):
                    assert marg[instance.order[p],instance.order[c]] == Q(sum(t[c-1] == p for t in expected),len(expected))
                    counters['marginals'] += 1
    # Independent arbitrary child-set constraints need not be downward closed.
    for _ in range(3):
        b = [[x * rng.randrange(2) for x in row] for row in a]
        vals = brute(instance, b)
        db = instance.suffix_table(b)
        assert instance.count_fast(b) == db[0][instance.full] == len(vals)
        probs = exact_path_probabilities(instance, b, db)
        assert set(probs) == set(vals)
        assert all(p == Q(1,len(vals)) for p in probs.values())
        counters['arbitrary_local_filter_instances'] += 1
    if instance.n:
        c = rng.randrange(1,instance.N)
        p = rng.randrange(c)
        cond = instance.factors({instance.order[c]:instance.order[p]})
        assert instance.count_fast(cond) == sum(t[c-1] == p for t in expected)
        forbid = instance.factors(forbidden=[(instance.order[p],instance.order[c])])
        assert instance.count_fast(forbid) == sum(t[c-1] != p for t in expected)
        counters['forced_forbidden_pairs'] += 1


def main():
    rng = Random(26832018)
    counters = dict(instances=0, exact_tree_probabilities=0, marginals=0,
                    arbitrary_local_filter_instances=0, forced_forbidden_pairs=0,
                    factorial_separations=0, rejected_invalid_inputs=0)
    for N in range(1,8):
        for m in (1,2,3):
            for _ in range(4):
                while True:
                    f = generate(rng,N,m)
                    if len({tuple(row) for row in f}) == N:
                        break
                check_instance(Instance(f),counters,rng)
    for N in range(2,10):
        instance = Instance([[1-Q(i,2*N)] for i in range(N)])
        assert len(brute(instance)) == 1
        assert instance.count_fast() == 1
        assert list(brute(instance)[0]) == list(range(N-1))
        assert len(list(product(*(range(c) for c in range(1,N))))) == factorial(N-1)
        counters['factorial_separations'] += 1
    for bad in ([[Q(1)],[Q(1)]], [[Q(2)]], [[0.5]], [], [[Q(1),Q(0)],[Q(0),Q(1)]]):
        try:
            Instance(bad)
        except (ValueError,TypeError):
            counters['rejected_invalid_inputs'] += 1
        else:
            raise AssertionError('Expected invalid or out-of-scope input rejection')
    restricted = Instance([['1'], ['3/5'], ['3/10'], ['1/10']])
    a = restricted.factors(forced={2: 1}, forbidden={(0, 3)},
                           child_sets={1: ({2}, {2, 3})})
    expected = brute(restricted, a)
    assert len(expected) == 2
    counters['restricted_fast_samples'] = 8
    for seed in range(counters['restricted_fast_samples']):
        sampled = restricted.sample_fast(Random(seed), factors=a)
        internal = tuple(restricted.inverse[sampled[restricted.order[c]]]
                         for c in range(1, restricted.N))
        assert internal in expected and restricted.validate(sampled)
    target = Path(__file__).with_name('verification-results.json')
    target.write_text(json.dumps({'status':'passed','seed':26832018,'counts':counters,
                                 'lean_compilation':'not_run'},indent=2)+'\n')
    print(target.read_text())

if __name__ == '__main__':
    main()
