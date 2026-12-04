"""Exact ratio/independence witnesses and finite synthetic reconstructions."""

from fractions import Fraction as F
from itertools import product
from math import exp, sqrt
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from continuous_potts import reconstruct  # noqa: E402


def k(q, theta, x, y):
    return theta * (x == y) + (1 - theta) / q


def exact_conditional_means():
    q, theta_up, theta_low, call_fidelity = 3, F(4, 5), F(7, 8), F(5, 7)
    joint_laws = []
    for root in range(q):
        laws = [[F() for _ in range(2)] for _ in range(2)]
        for a, b, wa, wb, wc in product(range(q), repeat=5):
            weight = k(q, theta_up, root, a) * k(q, theta_up, root, b)
            weight *= k(q, theta_low * call_fidelity, a, wa)
            weight *= k(q, theta_low * call_fidelity, a, wb)
            weight *= k(q, theta_low * call_fidelity, b, wc)
            laws[wa == wb][wa == wc] += weight
        joint_laws.append(laws)
    assert joint_laws[0] == joint_laws[1] == joint_laws[2]
    s = sum(joint_laws[0][1])
    c = joint_laws[0][0][1] + joint_laws[0][1][1]
    a = (q * s - 1) / (q - 1)
    b = (q * c - 1) / (q - 1)
    assert a == (theta_low * call_fidelity)**2
    assert b / a == theta_up**2

    # Correlating the two grandparent states preserves independence of block scores.
    mix = [[F() for _ in range(2)] for _ in range(2)]
    for i, j, u, v in product(range(q), range(q), range(2), range(2)):
        mix[u][v] += k(q, F(2, 3), i, j) * sum(joint_laws[i][u]) * sum(joint_laws[j][v]) / q
    assert mix[1][1] == s * s
    assert sum(sum(row) for row in mix) == 1
    print("PASS: exact three-state cousin ratio and independence across correlated blocks")


def make_tree(labels, branching):
    if len(labels) == 1:
        return labels[0]
    chunk = len(labels) // branching
    return tuple(make_tree(labels[j:j+chunk], branching) for j in range(0, len(labels), chunk))


def canonical(tree):
    if isinstance(tree, int):
        return (tree,)
    return tuple(sorted(canonical(child) for child in tree))


def draw_batch(tree, q, length, n, count, rng):
    fidelity = [exp(-t) for t in length]

    def descend(node, depth, state, y):
        if isinstance(node, int):
            y[node] = state
        else:
            for child in node:
                new = state if rng.random() < fidelity[depth] else rng.randrange(q)
                descend(child, depth + 1, new, y)

    rows = []
    for _ in range(count):
        y = [0] * n
        descend(tree, 0, rng.randrange(q), y)
        rows.append(tuple(y))
    return rows


def check_synthetic():
    rng = random.Random(812)
    configurations = [
        (5, 2, (1.0, 1.2, 0.8), (3,), (0.159,)),
        (3, 2, (0.8, 1.1, 0.9, 1.2), (1, 3, 4), (0.24, 0.151, 0.127)),
        (3, 3, (1.2, 0.8), (1, 2), (0.195, 0.146)),
    ]
    for q, b, profile, ends, scales in configurations:
        h = len(profile)
        n = b**h
        labels = list(range(n))
        rng.shuffle(labels)
        tree = make_tree(labels, b)
        length = [profile[d - 1] * scales[next(j for j, stop in enumerate(ends) if stop >= d)]
                  for d in range(1, h + 1)]
        batch_size = 3500
        batches = tuple(draw_batch(tree, q, length, n, batch_size, rng) for _ in range(len(ends) + 1))
        got = reconstruct(batches, q, b, profile, ends, (0.08, 0.26))
        assert canonical(got.rooted_hierarchy) == canonical(tree)
        for observed, target, depth in zip(got.scales, scales, ends):
            assert abs(observed - target) <= 5 / sqrt(batch_size * b**(depth - 1))
        print(f"PASS: q={q}, b={b}, height={h}, {len(ends)} continuous scales")


if __name__ == "__main__":
    exact_conditional_means()
    check_synthetic()
