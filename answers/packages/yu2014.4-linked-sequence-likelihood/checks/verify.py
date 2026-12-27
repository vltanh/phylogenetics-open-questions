"""Independent conditional pruning, exact integration and inference tests."""

import sys
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))

from algebra import Poly, bernstein_upper, grid, maximize, variable
from sequence_ml import Arc, Network, Node, joint, locus, profiles, ranked, tree, trio


@lru_cache(maxsize=None)
def rule(a, rate, degree):
    """Integrate against t^(rate-1) on [a,1] by solving the exact moment equations."""
    n = degree+1
    nodes = tuple(a + Q(i+1, n+1)*(1-a) for i in range(n))
    system = [[z**k for z in nodes] + [Q(1, k+rate)*(1-a**(k+rate))]
              for k in range(n)]
    for i in range(n):
        p = system[i][i]
        system[i] = [x/p for x in system[i]]
        for j in range(n):
            if i != j:
                q = system[j][i]
                system[j] = [x-q*y for x, y in zip(system[j], system[i])]
    weights = tuple((z, row[-1]) for z, row in zip(nodes, system))
    for k in range(n):
        assert sum(w*z**k for z, w in weights) == (1-a**(k+rate))*Q(1, k+rate)
    return weights


def prune(rows, pair, u, v):
    """Conditional likelihood at the first ancestor of pair, with path factors u,u,v."""
    k = next(i for i in range(3) if i not in pair)

    def transition(a, b, f):
        return (1-f)/4 + (f if a == b else 0)

    def site(x):
        return sum(transition(a, x[pair[0]], u) * transition(a, x[pair[1]], u)
                   * transition(a, x[k], v) for a in "ACGT") / 4

    return prod(site(x) for x in zip(*rows))


def integrate(rows, pair, x, y):
    """Exact integral over waiting times for the clocked tree at D=2, mu=1."""
    s, D = len(rows[0]), 2
    outside = sum(w*z * prune(rows, first, x*y*u, x*y*u*v**2)
                  for u, w in rule(Q(0), 3*D, 3*s)
                  for v, z in rule(Q(0), D, 2*s)
                  for first in combinations(range(3), 2))
    inside = sum(w*z * prune(rows, pair, x*u, x*y**2*v**2/u)
                 for u, w in rule(y, D, 3*s)
                 for v, z in rule(Q(0), D, 2*s))
    return D**2 * (y**D * outside + inside)


def examples():
    h = k = y = Q(1, 2)
    g = variable("g")
    net = trio(h, k, y, g)
    origins = (0, 1, 2)
    a, b = ("AA", "AA", "CC"), ("CC", "AA", "AA")
    loci = [(origins, a), (origins, b)]
    models = {}
    for pair in combinations(range(3), 2):
        T = tree(pair, h*k, y)
        models[pair] = joint(T, loci)
        for data in (a, b, ("A", "C", "G"), ("TG", "AA", "TA")):
            assert locus(T, origins, data)({}) == integrate(data, pair, h*k, y)
    U, V = Q(18809983, 66437775360), Q(15641279, 66437775360)
    assert U > V
    assert locus(net, origins, a) == g*U + (1-g)*V
    assert locus(net, origins, b) == g*V + (1-g)*U
    assert models[0, 1] == models[1, 2] == Poly.cast(U*V)
    assert models[0, 2] == Poly.cast(V*V)
    p = models["hybrid"] = joint(net, loci)
    top = ((U+V)/2)**2
    assert p == top - (g-h)**2 * (U-V)**2
    assert top == Q(3663239053681, 54493555491183001600)
    assert grid(models, 8).likelihood == top
    for m in (1, 3, 8, 9):
        fit = grid(models, m)
        assert fit.likelihood <= top <= fit.ceiling <= fit.likelihood + p.variation/m
    tol = Q(1, 10**13)
    fit = maximize(models, tol)
    assert fit.winner == "hybrid" and fit.point == {"g": h}
    assert fit.likelihood == top and fit.gap <= tol
    assert maximize(models, tol, limit=0).gap > tol
    print(f"U = {U}, V = {V}, hybrid optimum = {top}, gamma = {h}")
    print(f"Best tree score = {U*V}, branch and bound gap <= {tol}")


def free_tree_lengths():
    origins = (0, 1, 2)
    loci = ((origins, ("AA", "AA", "CC")), (origins, ("CC", "AA", "AA")))
    a, b, c, d, g = map(variable, "abcdg")
    bound = Q(297151, 1494849945600)
    for pair in combinations(range(3), 2):
        tips = tuple(Node(Arc(3 if i in pair else 4, x)) for i, x in enumerate((a, b, c)))
        T = Network(tips + (Node(Arc(4, d)),))
        p = joint(T, loci)
        assert bernstein_upper(p) == bound
        assert p(dict(a=Q(1, 4), b=Q(1, 4), c=Q(1, 4), d=1)) == (
            joint(tree(pair, Q(1, 4), 1), loci)({}))
    h, y = Q(31, 32), Q(1, 8)
    hybrid = joint(trio(h, h, y, g), loci)
    witness = hybrid(dict(g=Q(1, 2)))
    assert bound < Q(2, 10**7) < Q(5, 10**7) < witness
    for (samples, data), other in ((loci[0], loci[1]), (loci[1], loci[0])):
        u = integrate(data, (0, 1), h*h, y)
        v = integrate(data, (1, 2), h*h, y)
        assert locus(trio(h, h, y, g), samples, data) == g*u + (1-g)*v
        assert u == integrate(other[1], (1, 2), h*h, y)
        assert u != v and ((u+v)/2)**2 == witness
    print(f"Free tree length ceiling = {bound}, clocked hybrid likelihood > 5/10000000")


def linkage():
    one = Network(())
    a = locus(one, (0, 0), ("A", "A"))({})
    b = locus(one, (0, 0), ("AA", "AA"))({})
    assert (a, b, b-a*a) == (Q(5, 32), Q(7, 256), Q(3, 1024))
    for s in range(9):
        rows = ("A"*s, "A"*s, "A"*s)
        grouping = profiles(rows)
        assert len(grouping) <= (s+1)**3
        assert sum(grouping.values()) == Q(1, 4**s)


def multi():
    g, h, k = variable("g"), variable("h"), variable("k")
    T = trio(h, k, Q(1, 2), g)
    rows = ("AG", "CG", "CA")
    p = locus(T, (0, 1, 2), rows)
    for z in (Q(1, 7), Q(1, 2), Q(1)):
        a, b = Q(1, 2), Q(2, 3)
        assert p(dict(g=z, h=a, k=b)) == locus(trio(a, b, a, z), (0, 1, 2), rows)({})
        value = z*integrate(rows, (0, 1), a*b, a) + (1-z)*integrate(rows, (1, 2), a*b, a)
        assert p(dict(g=z, h=a, k=b)) == value
    # Two lineages start at the hybrid. Compare against a tree conditioned on their destinations.
    a, b = Arc(1, Q(1, 2), 3, 2), Arc(2, Q(2, 3), 3, 1)
    R = (Node(Arc(3, Q(2, 3), 2, 3)), Node(Arc(3, Q(1, 2), 2, 0)))
    N = Network((Node(a, b, g),) + R, 3, 1)
    pair = ("AT", "AT")
    score = locus(N, (0, 0), pair)
    assert any(tag == (("g", 2),) for tag, _ in score.terms)
    value = 0
    for flags in product((False, True), repeat=2):
        w = prod(g if f else 1-g for f in flags)
        if flags[0] == flags[1]:
            same = Network((Node(a if flags[0] else b),)+R, 3, 1)
            value += w * locus(same, (0, 0), pair)
            continue
        nodes = tuple(Node(Arc(A.parent+1, A.z, A.D, A.mu))
                      for A in (a if f else b for f in flags))
        ends = tuple(Node(Arc(4, v.first.z, v.first.D, v.first.mu)) for v in R)
        value += w * locus(Network(nodes+ends, 3, 1), (0, 1), pair)
    assert value == score
    assert locus(N, (0,), ("",)) == Poly.cast(1)
    assert locus(N, (0, 1), ("", "")) == Poly.cast(1)
    # A hybrid reached by lineages from a shared finite edge.
    total = sum(locus(trio(Q(2, 3), Q(1, 2), Q(3, 4), g), (1, 1, 2), pattern)
                for pattern in product("ACGT", repeat=3))
    assert total == Poly.cast(1)
    # Distinct reticulations with a common ancestor.
    ladder = Network((Node(Arc(1, Q(1, 2)), Arc(2, Q(1, 4)), g),
                      Node(Arc(2, Q(1, 2)), Arc(3, Q(1, 4)), h),
                      Node(Arc(3, Q(1, 2))),))
    probs = [locus(ladder, (0, 1, 2), row) for row in product("ACGT", repeat=3)]
    assert sum(probs) == Poly.cast(1)
    assert all(p(dict(g=Q(1, 2), h=Q(2, 5))) > 0 for p in probs)


def dating():
    g, h, k, y = map(variable, ("g", "h", "k", "y"))
    template = trio(1, 1, 1, g)
    ranks = (0, 0, 0, 1, 2, 2, 3)
    model = ranked(template, ranks, (h, k, y), 2)
    assert model == trio(h, k, y, g)
    # Equal ages have zero separating duration, including the hybrid parent case.
    tie = ranked(template, (0, 0, 0, 1, 1, 1, 2), (h, y), 2)
    assert tie == trio(h, 1, y, g)
    branches = Network((Node(Arc(2, 1, 2, 1)), Node(Arc(2, 1, 3, 2))), 7, 3)
    timed = ranked(branches, (0, 0, 2), (h, k), 6)
    x = h*k
    assert timed == Network((Node(Arc(2, x**3, 2, 1)), Node(Arc(2, x**2, 3, 2))), 7, 3)
    pair = ("AT", "AC")
    p = locus(timed, (0, 1), pair)
    direct = Network((Node(Arc(2, Q(1, 27), 2, 1)), Node(Arc(2, Q(1, 9), 3, 2))), 7, 3)
    assert p(dict(h=Q(1, 2), k=Q(2, 3))) == locus(direct, (0, 1), pair)({})
    # Optimize a common age variable and inheritance over a hybrid and the tree resolutions.
    data = [((0, 1, 2), ("AA", "AA", "CC")), ((0, 1, 2), ("CC", "AA", "AA"))]
    z = Q(31, 32)
    hybrid = ranked(template, ranks, (z, z, y), 2)
    scores = {i: joint(tree(i, z*z, y), data) for i in combinations(range(3), 2)}
    scores["hybrid"] = joint(hybrid, data)
    fit = grid(scores, 8)
    assert fit.winner == "hybrid" and fit.point["g"] == Q(1, 2)
    assert fit.likelihood > Q(5, 10**7)
    assert fit.likelihood <= fit.ceiling


def malformed():
    for f in (lambda: Arc(1, 0), lambda: Arc(1, 0.5), lambda: Arc(1, 1, 0),
              lambda: Arc(1, 1, 2, -1), lambda: Node(Arc(1, 1), Arc(1, 1)),
              lambda: Network((Node(Arc(0, 1)),)), lambda: Node(Arc(1, 1), Arc(2, 1), 2),
              lambda: locus(Network(()), (1,), ("A",)), lambda: profiles(("N", "A")),
              lambda: profiles(("AA", "C")), lambda: maximize({}, Q(1, 2)),
              lambda: ranked(Network(()), (), (), 2),
              lambda: ranked(Network(()), (0,), (), 0),
              lambda: ranked(tree((0, 1), 1, 1), (0, 0, 0, 1, 0), (1,), 2),
              lambda: ranked(tree((0, 1), 1, 1), (0, 0, 0, 1, 2), (1, 1), 3),
              lambda: ranked(tree((0, 1), 1, Q(1, 2)), (0, 0, 0, 1, 2), (1, 1), 2)):
        try:
            f()
        except ValueError:
            continue
        raise AssertionError("invalid input accepted")


if __name__ == "__main__":
    examples()
    linkage()
    free_tree_lengths()
    multi()
    dating()
    malformed()
    print("Exact integration, topology search, linkage, inheritance and validation checks passed.")
