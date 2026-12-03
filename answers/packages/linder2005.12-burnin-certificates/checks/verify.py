#!/usr/bin/env python3
"""Independent exact checks for the adaptive and phylogenetic calculations."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path
import json
import random
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from jc69_envelopes import evidence_bounds, leaf_paths, likelihood_bounds


def finite_kernel(state, prior, likelihood, upper, jump):
    """Split an independence Metropolis mixture with identity local moves."""
    b = sum(p*u for p, u in zip(prior, upper))
    r = tuple(z/u for z, u in zip(likelihood, upper))
    marked = [Q(0)] * len(prior)
    surviving = [Q(0)] * len(prior)
    surviving[state] += 1-jump
    for y, p in enumerate(prior):
        q = p*upper[y]/b
        accept = min(Q(1), r[y]/r[state])
        marked[y] += jump*q*r[y]
        surviving[y] += jump*q*(accept-r[y])
        surviving[state] += jump*q*(1-accept)
    assert sum(marked)+sum(surviving) == 1
    return marked, surviving, b


def verify_adaptive():
    init = (Q(1, 2), Q(1, 2))
    likelihood = (Q(1, 4), Q(3, 4))
    z = sum(p*l for p, l in zip(init, likelihood))
    posterior = tuple(p*l/z for p, l in zip(init, likelihood))
    cutoff = Q(1, 3)
    ordinary = {(0, Q(1)): Q(1)}
    no_mark_at_budget = Q(0)
    for t in range(1, 13):
        following = defaultdict(Q)
        marked_mass = [Q(0)]*2
        for (state, h_old), weight in ordinary.items():
            ceiling = ((Q(1), Q(3, 4)), (Q(1, 4), Q(1)))[(state+t) % 2]
            jump = (Q(1, 4), Q(3, 4))[state]
            low = (Q(1, 3), Q(1, 2))[state]
            marked, alive, b = finite_kernel(state, init, likelihood, ceiling, jump)
            assert tuple(marked) == tuple(jump*z*p/b for p in posterior)
            h = h_old*(1-jump*low/b)
            for y in range(2):
                marked_mass[y] += weight*marked[y]
                if h <= cutoff:
                    no_mark_at_budget += weight*alive[y]
                else:
                    following[y, h] += weight*alive[y]
        assert sum(weight/h for (_, h), weight in following.items()) <= 1
        assert tuple(marked_mass) == tuple(sum(marked_mass)*p for p in posterior)
        ordinary = following
    assert no_mark_at_budget <= cutoff
    assert no_mark_at_budget > 0
    print("Adaptive posterior marks and risk budget verified over 12 exact steps")


def verify_intervals():
    rng = random.Random(70331)
    grid = tuple(Q(i, 8) for i in range(9))
    count = 0
    for tree in (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))):
        paths = leaf_paths(tree)
        edges = {p[:i] for p in paths.values() for i in range(1, len(p)+1)}
        for _ in range(40):
            box = {e: tuple(sorted(rng.sample(grid, 2))) for e in sorted(edges)}
            sites = tuple(
                {leaf: rng.randrange(4) for leaf in paths if rng.randrange(3)>0}
                for _ in range(rng.randint(1, 3))
            )
            l, u = likelihood_bounds(tree, box, sites)
            prior_lo, prior_hi = evidence_bounds(((Q(1, 3), l, u), (Q(2, 3), l, u)))
            assert (prior_lo, prior_hi) == (l, u)
            for _ in range(5):
                x, y = (
                    {e: rng.choice(tuple(v for v in grid if lo <= v <= hi)) for e, (lo, hi) in box.items()}
                    for _ in range(2)
                )
                lx, ux = likelihood_bounds(tree, {e: (z, z) for e, z in x.items()}, sites)
                ly, uy = likelihood_bounds(tree, {e: (z, z) for e, z in y.items()}, sites)
                assert lx == ux and ly == uy
                assert l <= lx <= u and l <= ly <= u
                assert abs(lx-ly) <= Q(3, 4)*len(sites)*sum(abs(x[e]-y[e]) for e in edges)
                count += 1
    print(f"{count} exact quartet pairs satisfy the JC69 intervals and fidelity bound")


def verify_nni():
    taxa = frozenset(range(5))
    cherries = tuple(frozenset(x) for x in combinations(taxa, 2))
    trees = tuple(frozenset((a, b)) for a, b in combinations(cherries, 2) if a.isdisjoint(b))
    assert len(trees) == 15
    neighbors = {
        x: tuple(y for y in trees if len(x & y)==1)
        for x in trees
    }
    assert all(len(ns)==4 for ns in neighbors.values())
    x = trees[0]
    y = next(z for z in trees if z != x and z not in neighbors[x])
    eps = Q(1, 50)
    big = Q(12)
    weights = {t: (1 if t == x else big if t == y else eps) for t in trees}
    posterior = {t: w/sum(weights.values()) for t, w in weights.items()}
    law = {t: Q(t == x) for t in trees}
    for n in range(1, 11):
        out = defaultdict(Q)
        for t in trees:
            for u in neighbors[t]:
                prob = min(1, weights[u]/weights[t])
                out[u] += law[t]*prob/4
                out[t] += law[t]*(1-prob)/4
        assert sum(out.values()) == 1
        tv = sum(abs(out[t]-posterior[t]) for t in trees)/2
        assert tv >= (1-eps)**n - posterior[x]
        law = out
    print("15-topology NNI graph and ten exact hidden-mode bounds checked")


def verify_region():
    weight = (Q(1, 10), Q(1, 5), Q(1, 20))
    pi = tuple(x/sum(weight) for x in weight)
    cond = (Q(1, 3), Q(2, 3), Q(0))
    lo, hi = Q(1, 4), Q(1, 12)
    certified = hi/(lo+hi)
    for n in range(1, 6):
        tv = Q(0)
        for sample in product(range(3), repeat=n):
            x = sample[0]
            trace = Q(1)
            for a, b in zip(sample, sample[1:]):
                trace *= Q(1, 2)*(Q(a == b) + pi[b])
            tv += abs((cond[x]-pi[x])*trace)/2
        assert tv == pi[2] and tv <= certified
    print("Five exact retained-path truncation bounds verified")


def metadata_check():
    top = Path(__file__).resolve().parents[1] / "lean"
    name = "BurnInCertificates"
    pal = top / "palomar" / name
    files = [top / name / "Main.lean", pal / "Challenge.lean", pal / "Solution.lean"]
    pat = r"^theorem (\w+)([\s\S]*?)(?= :=)"
    signatures = [dict(re.findall(pat, path.read_text(), re.M)) for path in files]
    assert signatures[0] == signatures[1] == signatures[2]
    targets = json.loads((pal / "comparator.json").read_text())["theorem_names"]
    assert set(signatures[0]) == {t.rsplit(".", 1)[1] for t in targets}
    print(f"{len(targets)} draft Lean statements aligned")


if __name__ == "__main__":
    verify_adaptive()
    verify_intervals()
    verify_nni()
    verify_region()
    metadata_check()
