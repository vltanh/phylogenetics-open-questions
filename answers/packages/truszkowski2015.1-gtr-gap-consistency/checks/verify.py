#!/usr/bin/env python3
"""Independent literal-sample and spectral checks; not a proof-kernel check.

Uses exact Fractions for all finite probability/moment identities, ordinary
floating point only for logarithm inequalities and SciPy's matrix exponential.
Run from any directory with Python 3, NumPy and SciPy available.
"""
from fractions import Fraction as F
from itertools import product, combinations
from collections import Counter
from math import log, sqrt
import json
import numpy as np
from scipy.linalg import expm


def kl(p, q):
    return sum(float(a) * (log(float(a)) - log(float(b)))
               for a, b in zip(p, q) if a)


def l1(p, q):
    return sum(abs(float(a - b)) for a, b in zip(p, q))


def iid_checks():
    laws = [[F(1, 2), F(1, 2)], [F(1, 7), F(6, 7)],
            [F(1, 6), F(1, 3), F(1, 2)],
            [F(1, 10), F(2, 10), F(3, 10), F(4, 10)]]
    worlds = 0
    moment_checks = 0
    for p in laws:
        d = len(p)
        for k in range(1, 6):
            mass = F(0)
            variances = [F(0)] * d
            excess = 0.0
            for x in product(range(d), repeat=k):
                worlds += 1
                w = F(1)
                for a in x:
                    w *= p[a]
                counts = Counter(x)
                r = [F(counts[a], k) for a in range(d)]
                mass += w
                for a in range(d):
                    variances[a] += w * (r[a] - p[a]) ** 2
                div = kl(r, p)
                hell = sum((sqrt(float(a)) - sqrt(float(b))) ** 2
                           for a, b in zip(r, p))
                chi = sum((a - b) ** 2 / b for a, b in zip(r, p))
                assert hell <= div + 2e-12
                assert l1(r, p) ** 2 <= 4 * div + 2e-12
                assert div <= float(chi) + 2e-12
                excess += float(w) * k * div
                lhs = k * sum(float(r[a]) * log(float(p[a])) for a in range(d))
                rhs = sum(log(float(p[a])) for a in x)
                assert abs(lhs - rhs) < 2e-12
            assert mass == 1
            for a in range(d):
                assert variances[a] == p[a] * (1-p[a]) / k
                moment_checks += 1
            assert excess <= d - 1 + 2e-12
    return {"iid_worlds": worlds, "exact_variance_identities": moment_checks,
            "iid_law_count_pairs": len(laws) * 5}


def cfn_tree(split, edge_fidelities):
    """Literal internal-state sum for a quartet, using rational kernels."""
    left, right = split
    root, other = 4, 5
    edges = [(root, left[0]), (root, left[1]), (root, other),
             (other, right[0]), (other, right[1])]
    out = {}
    for leaves in product(range(2), repeat=4):
        mass = F(0)
        for internal in product(range(2), repeat=2):
            values = leaves + internal
            w = F(1, 2)
            for (a, b), f in zip(edges, edge_fidelities):
                w *= (1 + f if values[a] == values[b] else 1 - f) / 2
            mass += w
        out[leaves] = mass
    assert sum(out.values()) == 1
    return out


def restrict(law, mask):
    out = {x: F(0) for x in product(range(2), repeat=len(mask))}
    for x, w in law.items():
        out[tuple(x[i] for i in mask)] += w
    return out


def category_checks():
    masks = list(combinations(range(4), 3))
    pairs = list(combinations(range(4), 2))
    base = cfn_tree(((0,1),(2,3)), [F(4,5),F(3,5),F(2,5),F(3,4),F(2,3)])
    rivals = [
        cfn_tree(((0,2),(1,3)), [F(4,5),F(3,5),F(3,5),F(3,4),F(2,3)]),
        cfn_tree(((0,3),(1,2)), [F(3,4),F(2,3),F(4,5),F(1,2),F(2,5)]),
        cfn_tree(((0,1),(2,3)), [F(3,4),F(4,5),F(3,5),F(2,3),F(1,3)]),
    ]
    p = [restrict(base, s) for s in masks]
    q = [[restrict(rival, s) for s in masks] for rival in rivals]
    errors = [max(l1(list(restrict(base, ab).values()),
                     list(restrict(rival, ab).values())) for ab in pairs)
              for rival in rivals]
    checks = 0
    total_mass = F(0)
    ez = 0.0
    beat_mass = [F(0)] * len(rivals)
    for observed in product(*[tuple(law) for law in p]):
        w = F(1)
        score_p = 0.0
        z = 0.0
        for c, x in enumerate(observed):
            w *= p[c][x]
            score_p += log(float(p[c][x]))
            z -= log(float(p[c][x]))
        total_mass += w
        ez += float(w) * z
        for j in range(len(rivals)):
            score_q = sum(log(float(q[j][c][x])) for c,x in enumerate(observed))
            # This is the least nonnegative tolerance making the candidate admissible.
            eta = max(0.0, score_p - score_q)
            assert 2 * errors[j] ** 2 <= 16*z + 8*eta + 2e-12
            checks += 1
            if score_q >= score_p:
                beat_mass[j] += w
    assert total_mass == 1
    assert ez <= 4*(8-1) + 1e-11
    for j, e in enumerate(errors):
        assert float(beat_mass[j]) * (2*e*e) <= 16*ez + 1e-11
    return {"literal_gapped_worlds": 8**4, "candidate_certificate_checks": checks,
            "exact_joint_mass": str(total_mass), "expected_global_regret": ez,
            "dimension_budget": 28}


def spectral_checks():
    rng = np.random.default_rng(20261129)
    checked = 0
    for q in [2, 3, 4, 6]:
        for case in range(8):
            pi = rng.uniform(.2, 1.2, q)
            pi /= pi.sum()
            if case == 0:
                pi[:] = 1/q
                rates = np.ones((q,q))
            else:
                rates = rng.uniform(.1, 2, (q,q))
                rates = (rates+rates.T)/2
            Q = rates * pi[None,:]
            np.fill_diagonal(Q, 0)
            np.fill_diagonal(Q, -Q.sum(axis=1))
            Q /= -pi @ np.diag(Q)
            for t in [.02, .4, 1.7]:
                P = np.diag(pi) @ expm(t*Q)
                pi_hat = P.sum(axis=1)
                A = P / np.sqrt(np.outer(pi_hat,pi_hat))
                values, U = np.linalg.eigh((A+A.T)/2)
                assert min(values) > 0
                H = U @ np.diag(np.log(values)) @ U.T
                t_hat = -pi_hat @ np.diag(H)
                Q_hat = H * np.sqrt(pi_hat[None,:]/pi_hat[:,None]) / t_hat
                assert np.max(np.abs(pi-pi_hat)) < 1e-12
                assert abs(t-t_hat) < 2e-10
                assert np.max(np.abs(Q-Q_hat)) < 2e-10
                checked += 1
    # Distinct eigenbases inside a repeated eigenspace must give the same inverse.
    U = np.eye(4)
    angle = .713
    V = U.copy()
    V[1:3,1:3] = [[np.cos(angle),-np.sin(angle)],[np.sin(angle),np.cos(angle)]]
    a = np.array([0., -2., -2., -5.])
    assert np.max(np.abs(U@np.diag(np.exp(a))@U.T - V@np.diag(np.exp(a))@V.T)) < 1e-12
    assert np.max(np.abs(U@np.diag(a)@U.T - V@np.diag(a)@V.T)) < 1e-12
    return {"gtr_parameter_recoveries": checked, "repeated_eigenspace_rotation": True}


def quartet_checks():
    """An exact finite pattern table separating every true-split GTR fit."""
    from math import lcm, prod
    from itertools import permutations

    def pair(x):
        return tuple((1 + (3 if i == j else -1) * x) / 16
                     for i, j in product(range(4), repeat=2))

    def determinant(p):
        def term(perm):
            inversions = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
            return (-1) ** inversions * prod(p[4*i + perm[i]] for i in range(4))
        return sum(term(perm) for perm in permutations(range(4)))

    s = F(9, 10)
    for r in [F(21, 20), F(101, 100), F(10001, 10000)]:
        # Pendants in leaf order, then the edge of split 13|24.
        a, b, c, d, e = s*s*r, s*s, s*r, s, 1/r
        assert all(0 < x < 1 for x in [a, b, c, d, e])
        assert a*e*b == s**4
        fast = [a*c, b*d, a*e*d, b*e*c, c*e*d]
        assert fast == [s**3*r*r, s**3, s**3, s**3, s**2]
        tables = [pair(x) for x in fast]
        dets = [determinant(p) for p in tables]
        assert dets == [x**3/256 for x in fast]
        gap = dets[0]*dets[1] - dets[2]*dets[3]
        assert gap > 0
        # Every determinant and every cofactor has magnitude at most one
        # on probability matrices, so a true split misses some fast table
        # by at least gap/4 in l1. Realize exact integer fast counts.
        sep = gap / 4
        unit = lcm(*(x.denominator for p in tables for x in p))
        n = unit * (1 + int(8192 / (unit * sep**2)))
        for p in tables:
            counts = [n*x for x in p]
            assert all(x > 0 and x.denominator == 1 for x in counts)
            assert sum(counts) == n
        # One all-A column per remaining nonempty mask. Fixing both
        # hidden states to A gives probability at least 4^(-6) per column.
        slow = 2**4 - 1 - len(fast)
        assert n * sep**2 > 16 * slow * 12 + 8
        # Product chi-square factor for the single perturbed fast pair.
        truth = pair(s**3)
        second = sum(x*x/y for x, y in zip(tables[0], truth))
        assert second == 1 + sum((x-y)**2/y for x, y in zip(tables[0], truth))
        assert second - 1 < 100 * (r-1)**2
    return {"joint_gtr_quartet_separation": True, "tilt_second_moment": True}


if __name__ == '__main__':
    result = {**iid_checks(), **category_checks(), **spectral_checks(), **quartet_checks()}
    print(json.dumps(result, indent=2, sort_keys=True))
