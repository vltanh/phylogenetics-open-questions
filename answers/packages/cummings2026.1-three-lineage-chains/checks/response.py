"""Exact unrooted probes, affine responses and witnesses for arbitrary chain counts."""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import permutations
from math import comb, prod

from compress import combine, cycle_summary, graft_observations, recover, summary
from forest_oracle import unrooted_quintet
from independent_audit import bubble, edge, ordered, step

HALF = Q(1, 2)
C = (HALF, HALF, HALF)
D = (HALF, Q(1, 4), Q(3, 4))
E = (Q(1, 3), Q(2, 5), Q(5, 7))


def route(law, segments):
    for seg in segments:
        if isinstance(seg, Q):
            law = step(law, lambda f: edge(f, seg))
        else:
            law = step(law, lambda f: bubble(f, *seg))
    return law


def summarize(segments):
    return summary([{"edge": seg} if isinstance(seg, Q) else dict(zip("gxy", seg))
                    for seg in segments])


def complete(law):
    roots = step(law, lambda f: edge(f, Q(0)))
    out = defaultdict(Q)
    for (tree,), mass in roots.items():
        out[unrooted_quintet(tree)] += mass
    assert all(w >= 0 for w in out.values())
    assert sum(out.values()) == 1
    return dict(out)


def graft(segments, omitted):
    """Quintet marginal of the labeled caterpillar in Theorem 16."""
    law = {(0,): Q(1)}
    for label in range(1, 6):
        if label != omitted:
            law = {ordered(f+(label,)): w for f, w in law.items()}
        if label < 5:
            law = step(law, lambda f: edge(f, HALF))
        if label == 3:
            law = route(law, segments)
            law = step(law, lambda f: edge(f, HALF))
    return complete(law)


def middle(law, outsider):
    return sum(w for (a, b), w in law.items() if outsider not in a+b)


def observed(segments):
    law = graft(segments, 3)
    quartet = sum(w for cherries, w in law.items()
                  if (0, 4) in cherries or (1, 5) in cherries)
    no_pair = sum(w for cherries, w in law.items() if all(max(c) > 2 for c in cherries))
    return quartet, no_pair, middle(graft(segments, 5), 4), middle(graft(segments, 4), 5)


def check_grafts():
    chains = [(), (HALF,), (C,), (D,), (E,), (C, HALF, D), (D, HALF, C),
              (C, HALF, D, Q(3, 4), E), (E, HALF, D, Q(3, 4), C)]
    for segments in chains:
        s = summarize(segments)
        obs = observed(segments)
        assert obs == graft_observations(s)
        assert recover(obs) == s
        # With all sampled lineages entering together, symmetry also erases count.
        law = complete(route({(0, 1, 2, 3, 4): Q(1)}, segments))
        assert len(law) == 15 and set(law.values()) == {Q(1, 15)}

    def four_law(f, chain):
        mass = route({f: Q(1)}, chain)
        return complete({ordered(h + (4,)): w for h, w in mass.items()})

    pair = ordered(((0, 1), 2, 3))
    singletons = (0, 1, 2, 3)
    for chain in chains:
        assert four_law(pair, chain) == four_law(pair, ())
        law = four_law(singletons, chain)
        _, _, d, v = summarize(chain)
        score = Q(1, 3)+v-Q(2, 15)*d
        for (a, b), w in law.items():
            assert w == ((1-score)/12 if 4 in a+b else score/3)

    for c, d in permutations((C, D, E), 2):
        _, _, a, h = cycle_summary(*c)
        _, _, b, k = cycle_summary(*d)
        for spacer in (HALF, Q(1, 4), Q(7, 9)):
            prefix = (E, HALF)
            suffix = (Q(3, 5), C)
            left = summarize(prefix + (c, spacer, d) + suffix)
            right = summarize(prefix + (d, spacer, c) + suffix)
            assert left[:3] == right[:3]
            assert left[3]-right[3] == summarize(prefix)[2]*(
                (1-b*spacer**6)*h - (1-a*spacer**6)*k)
    print("PASS all quintet probes, full four-lineage orbits, paired entries and five-lineage symmetry")


def check_edge_mimic():
    first = cycle_summary(HALF, Q(9, 10), Q(9, 10))
    assert first == (Q(19, 20), Q(3429, 4000), Q(5877441, 8000000), Q(1, 12000))

    def candidate(s):
        a = (s+2)/4
        b = (first[0]*a)**3/first[1]
        t = 8*b-3*s
        p = (s**3-t)/(3*s)
        d = (t*t-2*p**3+4*t+6*p)/16
        v = (2-3*s+6*p-t)/24
        assert v == -(6859*(2-s)**4+16*s**3+64*s)/(1316736*s)
        r2 = s**2-4*p
        assert 0 < r2 < min(s**2, (2-s)**2)
        z6 = -first[3]/(first[2]*v)
        assert 0 < z6 < 1
        assert first[1]*b == (first[0]*a)**3
        assert first[3]+first[2]*z6*v == 0
        return first[2]*d - (first[0]*a)**6

    lo, hi = Q(1472, 1000), Q(1473, 1000)
    assert candidate(lo) > 0 > candidate(hi)
    for _ in range(32):
        mid = (lo+hi)/2
        if candidate(mid) > 0:
            lo = mid
        else:
            hi = mid
    assert candidate(lo) > 0 >= candidate(hi)
    for g, x, y in (C, D, E, (HALF, Q(131, 155), Q(119, 155))):
        a, b, _, v = cycle_summary(g, x, y)
        r, s = g*(1-x), (1-g)*(1-y)
        assert b-a**3+Q(3, 2)*v == -g*(1-g)*(r-s)**2*((1+g)*r+(2-g)*s)
        if b == a**3:
            assert v < 0
    print("PASS exact sign bracket, spacer constraint and single-cycle obstruction")


def check_derivative():
    p = (HALF, HALF, Q(1, 4), HALF)
    def block(point):
        g, x, y, z = point
        return combine(cycle_summary(g, x, y), (z, z**3, z**6, 0))
    # Lagrange differentiation at the left endpoint of equally spaced nodes.
    # Each variable occurs to degree at most six in the polynomial block map.
    h = Q(1, 100)
    n = 6
    J = []
    for j in range(4):
        shifts = [block(tuple(x + (k*h if i == j else 0) for i, x in enumerate(p)))
                  for k in range(n+1)]
        J.append([sum((-1)**(k+1)*comb(n, k)*(shifts[k][i]-shifts[0][i])/(k*h)
                      for k in range(1, n+1)) for i in range(4)])
    det = Q(0)
    for perm in permutations(range(4)):
        parity = sum(perm[i] > perm[j] for i in range(4) for j in range(i+1, 4))
        det += (-1)**parity * prod(J[i][perm[i]] for i in range(4))
    assert det == -Q(240141, 2199023255552)
    print("PASS exact Jacobian witness by independent polynomial differentiation")


def run():
    check_grafts()
    check_edge_mimic()
    check_derivative()


if __name__ == "__main__":
    run()
