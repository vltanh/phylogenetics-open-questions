#!/usr/bin/env python3
"""Independent exact checks of fibre certificates, scores and conditional channels."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
import json
import random
from score import score, solve, analyze
from fibres import (C, SWAPS, certificate, compatible, determinant, encode,
                    observation, perturb, relabelled, validate)


def random_matrix(rng):
    while True:
        rows = []
        for _ in range(2):
            r = [rng.randint(1, 15) for _ in range(4)]
            rows.append([F(x, sum(r)) for x in r])
        a = [rows[0], rows[1], list(reversed(rows[1])), list(reversed(rows[0]))]
        if determinant(a):
            return a


def descendant_law(p, a, b, k, ell):
    return [[sum(p[i] * sum(a[i][j] * k[j][x] for j in range(4)) *
                  sum(b[i][j] * ell[j][y] for j in range(4)) for i in range(4))
             for y in range(len(ell[0]))] for x in range(len(k[0]))]


def polynomial_checks():
    # After clearing denominators both identities are multiaffine in the
    # other variables and of degree at most two in the mixing parameter.
    for t in (-1, 0, 1):
        for x, y, a, b, c, d in product((0, 1), repeat=6):
            old = (1-2*t)*(x*a*c + y*b*d)
            mixed = (((1-t)*x*c-t*y*d)*((1-t)*a+t*b)
                     + ((1-t)*y*d-t*x*c)*((1-t)*b+t*a))
            assert mixed == old
            n1, n2 = (1-t)*x*a-t*y*b, (1-t)*c*a-t*d*b
            q1, q2 = (1-t)*x-t*y, (1-t)*c-t*d
            assert n1*q2 - n2*q1 + t*(1-t)*(a-b)*(x*d-y*c) == 0
    for _, sigma in SWAPS:
        assert all(sigma[sigma[i]] == i and sigma[C[i]] == C[sigma[i]] for i in range(4))


STATES = range(4)
ROOT = [F(x, 17) for x in (4, 8, 2, 3)]
EDGE = [[F(x, 10) for x in row] for row in
        [[7, 1, 1, 1], [1, 6, 1, 2], [2, 1, 6, 1], [1, 1, 1, 7]]]


def intensity(p):
    return sum(p[i]**2/p[C[i]] for i in STATES)


def leaves(tree):
    if isinstance(tree, str):
        return [tree]
    return [x for child in tree for x in leaves(child)]


def leaf_law(tree, observed, edge):
    """Prune a tree with arbitrary internal degrees and one matrix per branch."""
    if isinstance(tree, str):
        return [F(observed.get(tree, i) == i) for i in STATES]
    ans = [F(1)] * 4
    for child in tree:
        partial = leaf_law(child, observed, edge)
        for i in STATES:
            ans[i] *= sum(edge[child][i][j]*partial[j] for j in STATES)
    return ans


def verify_tree(tree, rng=None):
    labels = leaves(tree)
    edge = {}
    paths = {}
    ancestors = {}

    def visit(node, path, channel):
        paths[node] = channel
        if isinstance(node, str):
            ancestors[node] = path
            return
        for child in node:
            q = EDGE if rng is None else random_matrix(rng)
            edge[child] = q
            matrix = [[sum(row[i]*q[i][j] for i in STATES) for j in STATES]
                      for row in channel]
            visit(child, path + [node], matrix)
    visit(tree, [], [[F(i == j) for j in STATES] for i in STATES])
    tables, separated = [], []
    for x, y in combinations(labels, 2):
        def probability(obs):
            likelihood = leaf_law(tree, obs, edge)
            return sum(a*b for a, b in zip(ROOT, likelihood))
        joint = [[probability({x: i, y: j}) for j in STATES] for i in STATES]
        tables.append(joint)
        common = [u for u in ancestors[x] if u in ancestors[y]][-1]
        p = [sum(ROOT[r]*paths[common][r][i] for r in STATES) for i in STATES]
        stat = score(joint)
        assert stat == intensity(p)
        assert score(list(zip(*joint))) == stat
        assert (stat == intensity(ROOT)) == (common == tree)
        if common == tree:
            separated.append([x, y])
            continue
        # An outgroup terminal yields the pair conditional on each root state.
        z = next(u for u in labels if ancestors[u][1:2] != ancestors[x][1:2])
        coeff = [[ROOT[r]*paths[z][r][k] for r in STATES] for k in STATES]
        for i, j in product(STATES, repeat=2):
            rhs = [probability({x: i, y: j, z: k}) for k in STATES]
            assert solve(coeff, rhs) == leaf_law(tree, {x: i, y: j}, edge)
    data = {"taxa": labels, "tables": tables}
    assert analyze(data)["root_pairs"] == separated
    return data


def snapshot(name, value):
    path = Path(__file__).with_name(name)
    assert json.loads(path.read_text()) == json.loads(json.dumps(value, default=encode)), name


def verify_examples():
    validate(ROOT, EDGE, EDGE)
    assert all(EDGE[i][j] < EDGE[j][j] for i in STATES for j in STATES if i != j)
    p = [sum(ROOT[i]*EDGE[i][j] for i in STATES) for j in STATES]
    assert p == [F(x, 170) for x in (43, 57, 27, 43)]
    assert len({ROOT[i]/ROOT[C[i]] for i in STATES}) == 4 and p[0] == p[3]
    data = verify_tree((("a", "b"), "c"))
    snapshot("pairs.json", data)
    snapshot("pairs_certificate.json", analyze(data))
    rng = random.Random(1729)
    for tree in [(("a", "b"), ("c", "d")), ((("a", "b"), "c"), "d"),
                 (("a", "b", "c"), "d", "e"), ("a", "b", "c", "d")]:
        verify_tree(tree, rng)


def main():
    count, strata = 0, {label: 0 for label, _ in SWAPS}
    rng = random.Random(20170307)
    k = [[F(i + j + 1, 3 * i + 6) for j in range(3)] for i in range(4)]
    ell = [[F(i + 1, 2 * i + 3), F(i + 2, 2 * i + 3)] for i in range(4)]
    for weights in product(range(1, 5), repeat=4):
        p = [F(x, sum(weights)) for x in weights]
        a, b = random_matrix(rng), random_matrix(rng)
        validate(p, a, b)
        collides = (p[0] == p[3] or p[1] == p[2] or
                    p[0] * p[2] == p[1] * p[3] or p[0] * p[1] == p[2] * p[3])
        assert collides == (len({p[i] / p[C[i]] for i in range(4)}) < 4)
        assert collides == any(compatible(p, s) for _, s in SWAPS)
        if not collides:
            assert certificate(p, a, b)["status"] == "separated-root-ratios"
            continue
        m = min([*p, *(p[i] * b[i][j] for i in range(4) for j in range(4))])
        eps = min(F(1, 4), m / 4)
        for label, sigma in SWAPS:
            if not compatible(p, sigma):
                continue
            models = []
            for t in (eps / 3, eps / 2, eps * F(3, 4)):
                n = perturb(p, a, b, sigma, t)
                validate(*n)
                assert observation(*n) == observation(p, a, b)
                assert descendant_law(*n, k, ell) == descendant_law(p, a, b, k, ell)
                assert not relabelled(n, (p, a, b))
                for earlier in models:
                    assert not relabelled(n, earlier)
                models.append(n)
                count += 1
                strata[label] += 1
    polynomial_checks()
    verify_examples()
    result = {"root_vectors": 4**4, "exact_alternatives": count, "by_collision": strata,
              "polynomial_grid": "multiaffine with quadratic parameter", "descendant_emission_checks": count,
              "status": "all exact checks passed"}
    snapshot("results.json", result)
    print("PASS exact fibres, polynomial identities, outgroups, joint scores and strict example")


if __name__ == "__main__":
    main()
