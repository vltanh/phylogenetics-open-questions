"""Independent regression checks for the pattern inequalities.

The exact checks enumerate genuine replicated site laws. The numerical checks
use the pairwise coalescent recursion on a temporal one-triangle species network,
including mixtures of GTR classes with different stationary distributions.
"""

import json
import math
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

import numpy as np
from screen import screen


def exact_replicated_law(n):
    transition = ((Q(3, 4), Q(1, 4)), (Q(1, 4), Q(3, 4)))
    law = {}
    for sister in product(range(2), repeat=n):
        for outgroup in range(2):
            weight = Q(1, 2)
            for state in sister:
                weight *= transition[outgroup][state]
            law[sister, outgroup] = weight
    return law


def exact_checks():
    A = ((Q(5, 16), Q(3, 16)), (Q(3, 16), Q(5, 16)))
    B = ((Q(3, 8), Q(1, 8)), (Q(1, 8), Q(3, 8)))
    D = ((Q(1, 2), Q(0)), (Q(0), Q(1, 2)))

    def bilinear(M, x, y):
        return sum(x[i] * M[i][j] * y[j] for i in range(2) for j in range(2))

    for n in range(1, 6):
        law = exact_replicated_law(n)
        assert sum(law.values()) == 1 and min(law.values()) > 0
        for i, j in product(range(n), repeat=2):
            for u, v in product(range(2), repeat=2):
                mass = sum(w for (s, c), w in law.items() if s[i] == u and s[j] == v)
                assert mass == (D if i == j else A)[u][v]
        for i in range(n):
            for u, v in product(range(2), repeat=2):
                assert sum(w for (s, c), w in law.items() if s[i] == u and c == v) == B[u][v]
        x, y = (Q(-3, 2), Q(7, 3)), (Q(2, 5), Q(-4, 7))
        lhs = sum(w * (sum(x[t] for t in s) + n * y[c]) ** 2 for (s, c), w in law.items())
        rhs = n * n * (bilinear(A, x, x) + 2 * bilinear(B, x, y) + bilinear(D, y, y))
        rhs += n * (bilinear(D, x, x) - bilinear(A, x, x))
        assert lhs == rhs

    det = lambda M: M[0][0] * M[1][1] - M[0][1] * M[1][0]
    assert det(A) * det(D) == det(B) ** 2

    # Merely having two exchangeable sisters is insufficient. A strictly positive
    # three-bit law has correlations a=1/10, b=1/2 and violates a >= b^2.
    a, b = Q(1, 10), Q(1, 2)
    bad = {
        (x, y, z): (1 + a * x * y + b * x * z + b * y * z) / 8
        for x, y, z in product((-1, 1), repeat=3)
    }
    assert min(bad.values()) > 0 and sum(bad.values()) == 1
    assert all(bad[x, y, z] == bad[y, x, z] for x, y, z in bad)
    assert a < b * b


def segment(laplace_rate, start, end, coalescence_rate, tail):
    """E[exp(-s T)] on one population interval, with an unconditional tail."""
    s, rate, length = laplace_rate, coalescence_rate, end - start
    return (
        math.exp(-s * start) * rate / (rate + s) * (-math.expm1(-(rate + s) * length))
        + math.exp(-rate * length) * tail
    )


def pair_transforms(s, times, rates, gamma):
    """Two hybrid-descendant sisters (A) and one sister/outgroup pair (B).

    times=(sister split, hybrid event, lower triangle node, root)
    rates=(shared below hybrid, upper hybrid route, lower hybrid route,
           shared with outgroup, above root).
    """
    split, hybrid, lower, root = times
    common, upper, lower_rate, shared, ancestral = rates
    tail = math.exp(-s * root) * ancestral / (ancestral + s)
    shared_transform = segment(s, lower, root, shared, tail)
    lower_transform = segment(s, hybrid, lower, lower_rate, shared_transform)
    upper_transform = segment(s, hybrid, root, upper, tail)
    sisters_at_hybrid = (
        gamma**2 * lower_transform
        + (1 - gamma) ** 2 * upper_transform
        + 2 * gamma * (1 - gamma) * tail
    )
    a = segment(s, split, hybrid, common, sisters_at_hybrid)
    b = gamma * shared_transform + (1 - gamma) * tail
    return a, b


def gtr_patterns(pi, exchangeabilities, times, rates, gamma):
    """Spectral integration of an arbitrary finite-state reversible rate matrix."""
    q = exchangeabilities * pi[np.newaxis, :]
    np.fill_diagonal(q, 0)
    np.fill_diagonal(q, -q.sum(axis=1))
    q /= -np.trace(q)
    root_pi = np.sqrt(pi)
    sym = root_pi[:, None] * q / root_pi[None, :]
    eigenvalues, vectors = np.linalg.eigh(sym)
    pair = [pair_transforms(max(0.0, -2 * eig), times, rates, gamma) for eig in eigenvalues]
    matrices = []
    for coordinate in (0, 1):
        transformed = vectors @ np.diag([t[coordinate] for t in pair]) @ vectors.T
        matrices.append(root_pi[:, None] * transformed * root_pi[None, :])
    return matrices


def check_matrices(A, B, p):
    assert np.max(np.abs(A.sum(axis=1) - p)) < 2e-12
    assert np.max(np.abs(B.sum(axis=1) - p)) < 2e-12
    residual = A - B @ np.diag(1 / p) @ B.T
    residual = (residual + residual.T) / 2
    minimum = float(np.linalg.eigvalsh(residual)[0])
    assert minimum > -3e-12
    sa, la = np.linalg.slogdet(A)
    sb, lb = np.linalg.slogdet(B)
    assert sa > 0 and sb > 0
    ld = np.log(p).sum()
    da, db = -(la - ld) / len(p), -(lb - ld) / len(p)
    assert 0 < da < 2 * db
    return da / (da + 2 * db), minimum


def numerical_checks():
    rng = np.random.default_rng(20261129)
    largest = 0.0
    for _ in range(120):
        times = np.cumsum(rng.uniform(0.01, 1.5, 4))
        rates = np.exp(rng.uniform(-3, 3, 5))
        gamma = rng.uniform(0.01, 0.99)
        weights = rng.dirichlet(np.ones(3))
        A = np.zeros((4, 4))
        B = np.zeros((4, 4))
        p = np.zeros(4)
        for weight in weights:
            pi = rng.dirichlet(np.full(4, 2.0))
            r = np.exp(rng.uniform(-2, 2, (4, 4)))
            r = (r + r.T) / 2
            ca, cb = gtr_patterns(pi, r, times, rates, gamma)
            A += weight * ca
            B += weight * cb
            p += weight * pi
        normalized, _ = check_matrices(A, B, p)
        largest = max(largest, normalized)

    # Extreme but finite positive parameters approaching the source's 1/2 bound.
    times = (1e-8, 2e-8, 3e-8, 1.00000003)
    rates = (1e-8, 1e-8, 1e-8, 1e8, 1.0)
    a, b = pair_transforms(1.0, times, rates, 0.999)
    endpoint = -math.log(a) / (-math.log(a) - 2 * math.log(b))
    assert 0.499 < endpoint < 0.5
    assert a > b * b
    return {
        "mixture_networks": 120,
        "largest_random_normalized_sister": largest,
        "finite_parameter_near_endpoint": endpoint,
    }


def screen_checks():
    here = Path(__file__).parent
    rejected = screen(json.loads((here / "example-rejected.json").read_text()))
    assert not rejected["compatible_necessary_conditions"]
    assert rejected["certificate"]["value"] == "-3/80"
    boundary = screen(json.loads((here / "example-boundary.json").read_text()))
    assert boundary["compatible_necessary_conditions"] and boundary["determinant_margin"] == "0"
    H = ((1, 1, 1, 1), (1, -1, 1, -1), (1, 1, -1, -1), (1, -1, -1, 1))

    def hadamard_pattern(eigenvalues):
        return [
            [
                str(sum(Q(H[i][t] * H[j][t], 16) * eigenvalues[t] for t in range(4)))
                for j in range(4)
            ]
            for i in range(4)
        ]

    stronger = screen(
        {
            "p": ["1/4"] * 4,
            "A": hadamard_pattern((Q(1), Q(1, 10), Q(2, 5), Q(2, 5))),
            "B": hadamard_pattern((Q(1), Q(2, 5), Q(2, 5), Q(2, 5))),
        }
    )
    assert Q(stronger["determinant_margin"]) > 0
    assert not stronger["compatible_necessary_conditions"]


if __name__ == "__main__":
    exact_checks()
    screen_checks()
    print(
        json.dumps(
            {
                "exact_replicated_laws": 5,
                "second_moment_identity": "exact",
                "finite_exchangeability_counterexample": "exact",
                "exact_screen_regressions": 3,
                **numerical_checks(),
            },
            indent=2,
        )
    )
