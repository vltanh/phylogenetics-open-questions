"""Independent small-tree, decision-wall and gradient checks for finite-temperature neighbor joining."""
from collections import defaultdict
from itertools import combinations
from math import exp, fsum, isclose, prod, sqrt
from random import Random

from decoder import Dual, distances, get, jc_likelihood, marginal, traces


def splits(edges, n):
    """Recover the displayed unrooted topology from actual descendant label sets."""
    desc = {i: frozenset([i]) for i in range(n)}
    taxa = frozenset(range(n))
    internal = set()
    for p, c, _ in edges:
        clade = desc[c]
        desc[p] = desc.get(p, frozenset()) | clade
        if 2 <= len(clade) <= n-2:
            other = taxa-clade
            internal.add(min(tuple(sorted(clade)), tuple(sorted(other)), key=lambda t: (len(t), t)))
    return frozenset(internal)


def verify_quartets():
    rng = Random(42)
    for beta in (0., .25, 1., 5., 24.):
        for _ in range(30):
            d = {pair: Dual(rng.uniform(.25, 4.), rng.uniform(-.7, .7))
                 for pair in combinations(range(4), 2)}
            observed = defaultdict(lambda: [0., 0.])
            for p, dp, tree, _ in traces(d, 4, beta):
                key, = splits(tree, 4)
                observed[key][0] += p
                observed[key][1] += p*dp
            sums = {t: get(d, *t)+get(d, *sorted(set(range(4))-set(t)))
                    for t in ((0, 1), (0, 2), (0, 3))}
            weights = {t: exp(-beta*v.value) for t, v in sums.items()}
            denom = fsum(weights.values())
            centered = fsum(weights[t]*sums[t].velocity/denom for t in sums)
            for t in sums:
                expected = weights[t]/denom
                assert abs(expected-observed[t][0]) < 3e-14
                assert abs(-beta*expected*(sums[t].velocity-centered)-observed[t][1]) < 2e-13
    for z in (-2., 0., 3.):
        beta = 80.
        delta = z/beta
        d = {(0,1): Dual(2), (2,3): Dual(2), (0,2): Dual(2+delta), (1,3): Dual(2),
             (0,3): Dual(3), (1,2): Dual(3)}
        p = fsum(m for m, _, e, _ in traces(d, 4, beta) if (0,1) in splits(e,4))
        assert isclose(p, 1/(1+exp(-z)), rel_tol=2e-13)


def main():
    verify_quartets()
    points = [(-.7, .2), (.2, -.8), (.8, .35), (-.12, .63), (.57, -.14), (-.65, -.5)]
    v = [(.29, -.14), (-.08, .22), (.11, -.07), (.21, .06), (-.16, .18), (.14, .23)]
    sequences = ["AC", "AT", "GC", "TC", "GT", "CA"]
    for n in (3, 4, 5, 6):
        d = distances(points[:n], v[:n])
        mass, deriv, support = [], [], set()
        for p, ds, tree, joins in traces(d, n, 2.):
            mass.append(p)
            deriv.append(p*ds)
            assert len(tree) == 2*n-3 and len(joins) == n-3
            topology = splits(tree, n)
            assert len(topology) == n-3
            support.add(topology)
        assert len(support) == prod(range(1, 2*n-4, 2))
        assert len(mass) == prod(i*(i-1)//2 for i in range(4, n+1))
        assert isclose(fsum(mass), 1., abs_tol=1e-13) and abs(fsum(deriv)) < 1e-13
        print(f"{n} taxa: {len(mass)} normalized traces and {len(support)} unrooted labelled topologies")

    n = 5
    delta = 2e-5
    p, vel, seq = points[:n], v[:n], sequences[:n]
    zero = [(0., 0.)]*n
    def shift(h):
        return [(x+h*dx, y+h*dy) for (x,y),(dx,dy) in zip(p,vel)]
    for beta in (0., .7, 3., 12.):
        log_m, gradient = marginal(p, vel, seq, beta)
        numeric = (marginal(shift(delta),zero,seq,beta)[0]-
                   marginal(shift(-delta),zero,seq,beta)[0])/(2*delta)
        assert isclose(gradient, numeric, abs_tol=2e-8), (gradient,numeric)
        print(f"beta={beta:g} log marginal={log_m:.8f}, gradient={gradient:.8f}, finite difference={numeric:.8f}")

    d = distances(p,vel)
    exact = 0.
    moment2 = 0.
    probgrad = 0.
    beta = 3.
    for w, score, edges, _ in traces(d,n,beta):
        like = jc_likelihood(edges, seq)
        point = like.velocity+like.value*score
        probgrad += w*like.value*score
        exact += w*point
        moment2 += w*point**2
    assert abs(probgrad)>1e-10
    rng = Random(603)
    trials = 2400
    draws = []
    for _ in range(trials):
        _, score, edges, _ = next(traces(d,n,beta,rng))
        like = jc_likelihood(edges,seq)
        draws.append(like.velocity+like.value*score)
    se = sqrt((moment2-exact**2)/trials)
    assert abs(fsum(draws)/trials-exact) < 5*se
    print(f"one-trace sampling: {trials} draws, deviation={(fsum(draws)/trials-exact)/se:.2f} standard errors")


if __name__ == "__main__":
    main()
