#!/usr/bin/env python3
"""Independent finite-system, raw-history, and boundary checks. No Lean build."""
from fractions import Fraction as Q
from itertools import product
import json
import math
from pathlib import Path
import random
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "src"))
from markov_geopip import evaluate, inverse, matvec, pip_tables


def weak(total, count):
    if count == 1:
        yield (total,)
    else:
        for first in range(total + 1):
            for tail in weak(total - first, count - 1):
                yield (first,) + tail


def positive(total):
    if total == 0:
        yield ()
    else:
        for first in range(1, total + 1):
            for tail in positive(total - first):
                yield (first,) + tail


def raw(rho, alpha, A, blocks, lengths, cats):
    value = rho * (1 - rho) ** (len(lengths) - 1) * alpha[cats[0]]
    i = 0
    for k, (length, category) in enumerate(zip(lengths, cats)):
        j = i + length
        value *= blocks[category][i][j]
        if k:
            value *= A[cats[k - 1]][category]
        i = j
    return value


def raw_layer(rho, alpha, A, blocks, z):
    n, m = len(blocks[0]) - 1, len(alpha)
    mass, best = Q(0), Q(0)
    for lengths in weak(n, z):
        for cats in product(range(m), repeat=z):
            weight = raw(rho, alpha, A, blocks, lengths, cats)
            mass += weight
            best = max(best, weight)
    return mass, best


def normalize(values):
    total = sum(values)
    return [Q(v, total) for v in values]


def fixture(n, m, rng, rho=None):
    alpha = normalize([rng.randrange(1, 5) for _ in range(m)])
    A = [normalize([rng.randrange(1, 5) for _ in range(m)]) for _ in range(m)]
    if rng.randrange(3) == 0:
        A = [[Q(int(b == (a + 1) % m)) for b in range(m)] for a in range(m)]
    empty = [rng.choice([Q(0), Q(1, 5), Q(1, 2), Q(1)]) for _ in range(m)]
    letters = [rng.randrange(2) for _ in range(n)]
    blocks = []
    for a in range(m):
        r = Q(a + 1, a + 3)
        p = Q(a + 1, a + 2)
        table = [[Q(0)] * (n + 1) for _ in range(n + 1)]
        for i in range(n + 1):
            table[i][i] = empty[a]
            emission = Q(1)
            for j in range(i + 1, n + 1):
                emission *= p if letters[j - 1] == 0 else 1 - p
                table[i][j] = (1 - empty[a]) * (1 - r) * r ** (j - i - 1) * emission
        blocks.append(table)
    return rho or rng.choice([Q(1), Q(1, 2), Q(1, 3)]), alpha, A, empty, blocks


def global_system(rho, alpha, A, blocks):
    m, n = len(alpha), len(blocks[0]) - 1
    states = list(product(range(n + 1), range(m)))
    T = [[(1 - rho) * blocks[a][i][j] * A[a][b] for j, b in states]
         for i, a in states]
    terminal = [rho * blocks[a][i][n] for i, a in states]
    d = len(states)
    system = [[Q(int(i == j)) - T[i][j] for j in range(d)] for i in range(d)]
    R = inverse(system)
    for i in range(d):
        for j in range(d):
            assert sum(system[i][k] * R[k][j] for k in range(d)) == int(i == j)
    suffix = matvec(R, terminal)
    moment = matvec(R, suffix)
    # Any improving path can have its repeated augmented states removed.
    best = terminal[:]
    for _ in range(d - 1):
        best = [max(terminal[i], max(T[i][j] * best[j] for j in range(d))) for i in range(d)]
    return (sum(alpha[a] * suffix[a] for a in range(m)),
            sum(alpha[a] * moment[a] for a in range(m)),
            max(alpha[a] * best[a] for a in range(m)))


def check_history(rho, alpha, A, blocks, result):
    history = result["map_history"]
    if result["map_joint_weight"] == 0:
        assert history is None
        return
    assert history and history[0]["start"] == 0
    assert history[-1]["end"] == len(blocks[0]) - 1
    assert len(history) <= len(alpha) * len(blocks[0])
    for left, right in zip(history, history[1:]):
        assert left["end"] == right["start"]
    lengths = tuple(item["end"] - item["start"] for item in history)
    cats = tuple(item["category"] for item in history)
    assert min(lengths) >= 0
    assert raw(rho, alpha, A, blocks, lengths, cats) == result["map_joint_weight"]


def main():
    rng = random.Random(17072017)
    counts = {"global_system_models": 0, "raw_series_layers": 0,
              "raw_map_models": 0, "iid_reductions": 0, "pip_counterexamples": 0}
    for n in range(6):
        for m in range(1, 4):
            for rho in [Q(1), Q(1, 2), Q(1, 3)]:
                args = fixture(n, m, rng, rho)
                result = evaluate(*args)
                likelihood, numerator, best = global_system(rho, args[1], args[2], args[4])
                assert result["likelihood"] == likelihood
                assert result["count_numerator"] == numerator
                assert result["map_joint_weight"] == best
                check_history(rho, args[1], args[2], args[4], result)
                counts["global_system_models"] += 1
                if n <= 2 and m <= 2:
                    mass, moment, raw_best = Q(0), Q(0), Q(0)
                    for z in range(1, 7):
                        layer, layer_best = raw_layer(rho, args[1], args[2], args[4], z)
                        mass += layer
                        moment += z * layer
                        raw_best = max(raw_best, layer_best)
                        assert 0 <= likelihood - mass <= (1 - rho) ** z
                        assert 0 <= numerator - moment <= (1 - rho) ** z * (z + 1 / rho)
                        counts["raw_series_layers"] += 1
                    assert raw_best == best
                    counts["raw_map_models"] += 1
    # Independent-category specialization: enumerate finite positive compositions.
    for n in range(5):
        for rho in [Q(1), Q(1, 2), Q(1, 3)]:
            _, alpha, _, empty, blocks = fixture(n, 3, rng, rho)
            A = [alpha[:] for _ in alpha]
            e = sum(alpha[a] * empty[a] for a in range(3))
            C = 1 / (1 - (1 - rho) * e)
            if n == 0:
                expected = rho * e * C
            else:
                expected = Q(0)
                for composition in positive(n):
                    value, i = Q(1), 0
                    for h in composition:
                        value *= sum(alpha[a] * blocks[a][i][i + h] for a in range(3))
                        i += h
                    k = len(composition)
                    expected += rho * (1 - rho) ** (k - 1) * C ** (k + 1) * value
            assert evaluate(rho, alpha, A, empty, blocks)["likelihood"] == expected
            counts["iid_reductions"] += 1
    categories = [{"nu": nu, "empty_column_probability": 0,
                   "column_probabilities": [0.25, 0.25]} for nu in [0.01, 0.02, 0.5]]
    empty, blocks = pip_tables(categories)
    rho, alpha = 0.5, [1.0, 0.0, 0.0]
    A = [[0.0, 1.0, 0.0], [0.0, 0.0, 1.0], [0.0, 0.0, 1.0]]
    one = raw(rho, alpha, A, blocks, (2,), (0,))
    two = raw(rho, alpha, A, blocks, (1, 1), (0, 1))
    bridge = raw(rho, alpha, A, blocks, (1, 0, 1), (0, 1, 2))
    assert bridge > one and bridge > two
    assert math.isclose(bridge / one, 25 * math.exp(-0.52))
    assert math.isclose(bridge / two, 12.5 * math.exp(-0.5))
    result = evaluate(rho, alpha, A, empty, blocks)
    assert result["map_joint_weight"] >= bridge
    assert any(part["start"] == part["end"] for part in result["map_history"])
    counts["pip_counterexamples"] += 1
    output = {"status": "passed", **counts}
    (ROOT / "checks/results.json").write_text(json.dumps(output, indent=2) + "\n")
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
