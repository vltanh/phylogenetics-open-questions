"""Exact histories, reconciliation and witness checks."""

import json
from fractions import Fraction as F
from pathlib import Path

from coalescent import clades, cost, labels, node, pmf, trees


def nni(t):
    if isinstance(t, int):
        return []
    a, b = t
    out = [node(z, b) for z in nni(a)] + [node(a, z) for z in nni(b)]
    if not isinstance(a, int):
        x, y = a
        out += [node(x, node(y, b)), node(y, node(x, b))]
    if not isinstance(b, int):
        x, y = b
        out += [node(node(a, x), y), node(node(a, y), x)]
    return out


def lca_cost(g, s):
    """LCA reconciliation by paths between mapped gene nodes."""
    parent = {}
    byset = {}
    internal = []

    def visit(t, par=None):
        C = labels(t)
        byset[C] = t
        parent[C] = par
        if not isinstance(t, int):
            if par is not None:
                internal.append(C)
            visit(t[0], C)
            visit(t[1], C)

    visit(s)

    def lca(C):
        return min((A for A in byset if C <= A), key=len)

    counts = {C: 0 for C in parent}

    def edges(t):
        if isinstance(t, int):
            return
        top = lca(labels(t))
        for child in t:
            v = lca(labels(child))
            while v != top:
                counts[v] += 1
                v = parent[v]
            edges(child)

    edges(g)
    return sum(counts[C] - 1 for C in internal)


def expand(t, k):
    if isinstance(t, int):
        return k if t == 0 else t
    return node(expand(t[0], k), expand(t[1], k))


def expected(p, t):
    return sum(w * cost(g, t) for g, w in p.items())


def margins(x, y, z):
    A = (
        x * y * z**6
        + 8 * x * y * z**3
        - 30 * x * y
        - 108 * x
        + 12 * y * z**3
        + 72 * y
        + 108
    ) / 108
    B = (
        x * y * z**6
        + 8 * x * y * z**3
        - 30 * x * y
        + 12 * x * z**3
        + 72 * x
        - 108 * y
        + 108
    ) / 108
    C = (
        -(
            19 * x * y * z**6
            + 20 * x * y * z**3
            - 108 * x * y * z
            - 60 * x * y
            + 90 * x * z**3
            + 270 * x * z
            - 360 * x
            + 120 * y * z**3
            + 90 * y * z
            + 540 * z
            - 540
        )
        / 540
    )
    D = (
        -(
            19 * x * y * z**6
            + 20 * x * y * z**3
            - 108 * x * y * z
            - 60 * x * y
            + 120 * x * z**3
            + 90 * x * z
            + 90 * y * z**3
            + 270 * y * z
            - 360 * y
            + 540 * z
            - 540
        )
        / 540
    )
    R = (
        -(
            19 * x * y * z**6
            - 40 * x * y * z**3
            - 108 * x * y * z
            + 150 * x * y
            + 30 * x * z**3
            + 180 * x * z
            - 360 * x
            + 120 * y * z**3
            + 270 * y * z
            + 540 * y
            + 360 * z
            - 1080
        )
        / 540
    )
    return sorted([A, A, B, B, C, D]), R


def check():
    s = node(node(node(1, 2), node(3, 4)), 0)
    r = node(node(node(1, 2), 4), node(0, 3))
    qs = {
        frozenset([1, 2]): F(7, 10),
        frozenset([3, 4]): F(99, 100),
        frozenset([1, 2, 3, 4]): F(9, 10),
    }
    p = pmf(s, qs)
    ts = trees(tuple(range(5)))
    assert len(p) == 105 and set(p) == set(ts)
    assert sum(p.values()) == 1 and min(p.values()) > 0
    # Cross-check the cost by a separate LCA path-count implementation.
    for g in ts:
        for t in ts:
            assert cost(g, t) == lca_cost(g, t)
    # Check the standard four-taxon published coalescent probabilities.
    for x, y in [(F(2, 3), F(3, 7)), (F(1, 10), F(99, 100)), (F(1), F(1))]:
        s4 = node(node(node(0, 1), 2), 3)
        p4 = pmf(s4, {frozenset([0, 1]): y, frozenset([0, 1, 2]): x})
        assert p4[s4] == 1 - F(2, 3) * (x + y) + x * y / 3 + x**3 * y / 18
        assert p4[node(node(0, 1), node(2, 3))] == x / 3 - x * y / 6 - x**3 * y / 18
    # Enumerate all trees independently of the NNI routine: sharing all but one
    # proper clade is precisely one rooted NNI move on a fully resolved tree.
    neighbors = nni(s)
    assert len(neighbors) == 6 and len(set(neighbors)) == 6
    assert set(neighbors) == {t for t in ts if len(clades(s) - clades(t)) == 1}
    z = expected(p, s)
    rv = expected(p, r)
    gamma = F(651578183, 60000000000)
    local = F(1668441817, 60000000000)
    assert z == F(77934128183, 30000000000)
    assert rv == F(155216678183, 60000000000)
    assert z - rv == gamma > 0
    assert min(expected(p, t) for t in ts) == rv
    assert min(expected(p, t) - z for t in neighbors) == local > gamma
    for x, y, z0 in [
        (F(7, 10), F(99, 100), F(9, 10)),
        (F(1, 3), F(2, 5), F(4, 7)),
        (F(9, 10), F(1, 2), F(3, 4)),
    ]:
        pp = pmf(
            s, {frozenset([1, 2]): x, frozenset([3, 4]): y, frozenset([1, 2, 3, 4]): z0}
        )
        actual = sorted(expected(pp, t) - expected(pp, s) for t in nni(s))
        mm, rr = margins(x, y, z0)
        assert actual == mm and expected(pp, r) - expected(pp, s) == rr
    # Ideal distributions after substituting a comb for the outgroup.
    k = 0
    for n in range(6, 10):
        k = node(k, n - 1)
        ss = expand(s, k)
        rr = expand(r, k)
        pp = {expand(g, k): v for g, v in p.items()}
        assert expected(pp, ss) - expected(pp, rr) == gamma
        assert min(expected(pp, t) - expected(pp, ss) for t in nni(ss)) >= min(
            local, F(1)
        )
        M = F((n - 1) * (n - 2), 2)
        qL = gamma / (4 * M * (n - 5))
        assert 0 < qL < 1 and 2 * M * (n - 5) * qL == gamma / 2
    report = {
        "reference_score": str(z),
        "rival_score": str(rv),
        "global_improvement": str(gamma),
        "smallest_nni_gap": str(local),
        "nni_gaps": [str(gap) for gap in sorted(expected(p, t) - z for t in neighbors)],
    }
    assert json.loads(Path(__file__).with_name("results.json").read_text()) == report
    print(
        "Coalescent weights, LCA scores, global witness and block substitutions passed."
    )


if __name__ == "__main__":
    check()
