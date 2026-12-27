"""Independent rational checks and a shared-parameter quartet sampler smoke test."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

from concordance import Complement, conditional_draw, insertion_history, occupancy_prior_weight, topology_count, weighted_draw
from quartet import quartet_evidence


def check_complements():
    for size in range(1, 12):
        for mask in range(1 << size):
            excluded = [x for x in range(size) if mask >> x & 1]
            draw = Complement(size, excluded)
            assert [draw.rank(i) for i in range(draw.size)] == [x for x in range(size) if x not in excluded]
    for taxa in range(3, 9):
        digits = tuple(range(2*k-3) for k in range(3, taxa))
        assert all(insertion_history(taxa, rank) == path for rank, path in enumerate(product(*digits)))
        assert topology_count(taxa) == prod(map(len, digits))
    almost_all = Complement(10**50, [0, 1, 10**50-1])
    assert almost_all.rank(0) == 2 and almost_all.rank(almost_all.size-1) == 10**50-2


def check_truncation():
    for epsilon in (Q(1, 10), Q(1, 100), Q(1, 1000)):
        alpha = epsilon**3
        l1 = (Q(1), epsilon**4, epsilon)
        l2 = (epsilon**4, Q(1), epsilon)
        first_omission = (epsilon + epsilon**4) / sum(l1)
        weights = {(x,y): occupancy_prior_weight(3, alpha, (x,y))*l1[x]*l2[y]
                   for x,y in product(range(3), repeat=2)}
        full = sum(weights.values())
        assert first_omission < 2*epsilon
        assert weights[2,2]/full > 1-epsilon


def check_joint_quartets():
    alpha = Q(2, 3)
    signs = tuple((1, *s) for s in product((1,-1), repeat=3))
    sites = ((signs[2], signs[2], signs[0]), (signs[4], signs[1]), (signs[3], signs[3]))
    shapes = (1, 2)
    tables = {a: tuple(tuple(quartet_evidence(t, locus, a) for t in range(3)) for locus in sites)
              for a in shapes}
    for a in shapes:
        for t in range(3):
            assert sum(quartet_evidence(t, (s, q), a) for s,q in product(signs, repeat=2)) == 1
    states = [(a,z) for a in shapes for z in product(range(3), repeat=3)]
    weights = {(a,z): occupancy_prior_weight(3, alpha, z) * prod(tables[a][i][t] for i,t in enumerate(z))
               for a,z in states}
    total = sum(weights.values())
    for a,z in states:
        for i in range(3):
            rest = z[:i] + z[i+1:]
            n = Counter(rest)
            w = [(alpha/3+n[t])*tables[a][i][t] for t in range(3)]
            # Verify the envelope transition independently of the sampler.
            known = {0, *rest}
            bound = max(tables[a][i])
            envelope = [w[t] if t in known else alpha/3*bound for t in range(3)]
            assert all(w[t] <= envelope[t] for t in range(3))
            accepted = [envelope[t] / sum(envelope) * (w[t]/envelope[t]) for t in range(3)]
            for t in range(3):
                other = (a, z[:i] + (t,) + z[i+1:])
                assert accepted[t]/sum(accepted) == weights[other] / sum(
                    weights[a, z[:i] + (s,) + z[i+1:]] for s in range(3))
    rng = Random(2407)
    z, a = [0,0,0], 1
    seen = Counter()
    tail_calls = 0
    for iteration in range(12_000):
        i = rng.randrange(4)
        if i == 3:
            a = weighted_draw([(x, prod(tables[x][j][t] for j,t in enumerate(z))) for x in shapes], rng)
        else:
            row = tables[a][i]
            z[i], used = conditional_draw(3, alpha, z[:i]+z[i+1:], row.__getitem__, [0], max(row), rng)
            tail_calls += used
        if iteration >= 1000:
            seen[a,tuple(z)] += 1
    assert tail_calls > 0
    tv = sum(abs(Q(seen[state], sum(seen.values()))-weights[state]/total) for state in states)/2
    assert tv < Q(12,100)
    print(f"Shared-shape quartet chain visited {len(seen)}/{len(states)} states, with TV error {float(tv):.3f}.")


if __name__ == "__main__":
    check_complements()
    check_truncation()
    check_joint_quartets()
    print("Exact complement ranks, conditional algebra, CFN normalization and truncation example verified.")
