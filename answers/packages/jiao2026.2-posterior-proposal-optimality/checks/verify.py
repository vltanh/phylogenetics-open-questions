#!/usr/bin/env python3
"""Independent exact-fraction Poisson checks; no Monte Carlo or Lean compilation."""
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random


def dot(pi, x, y):
    return sum((p * a * b for p, a, b in zip(pi, x, y)), F(0))


def mv(a, x):
    return [sum((b * c for b, c in zip(row, x)), F(0)) for row in a]


def solve(a, b):
    """Exact Gaussian elimination, independent of the energy calculations."""
    n = len(b)
    rows = [[F(v) for v in row] + [F(rhs)] for row, rhs in zip(a, b)]
    for j in range(n):
        k = next(k for k in range(j, n) if rows[k][j])
        rows[j], rows[k] = rows[k], rows[j]
        scale = rows[j][j]
        rows[j] = [v / scale for v in rows[j]]
        for i in range(n):
            if i != j:
                scale = rows[i][j]
                rows[i] = [x - scale * y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def poisson(pi, p, f):
    n = len(pi)
    a = [[F(i == j) - p[i][j] + pi[j] for j in range(n)] for i in range(n)]
    u = solve(a, f)
    pu = mv(p, u)
    assert all(u[i] - pu[i] == f[i] for i in range(n))
    assert sum((pi[i] * u[i] for i in range(n)), F(0)) == 0
    return u


def variance(pi, p, f):
    u = poisson(pi, p, f)
    return 2 * dot(pi, f, u) - dot(pi, f, f), u


def mh(pi, q):
    n = len(pi)
    p = [[F(0) for _ in pi] for _ in pi]
    for i in range(n):
        for j in range(n):
            if i != j:
                p[i][j] = min(pi[i] * q[i][j], pi[j] * q[j][i]) / pi[i]
        p[i][i] = 1 - sum(p[i])
    assert all(all(v >= 0 for v in row) and sum(row) == 1 for row in p)
    assert all(pi[i] * p[i][j] == pi[j] * p[j][i] for i in range(n) for j in range(n))
    return p


def energy(pi, p, u):
    return sum((pi[i] * p[i][j] * (u[i] - u[j]) ** 2
                for i in range(len(pi)) for j in range(len(pi))), F(0)) / 2


def analyze(pi, q, model, h):
    n, k = len(pi), max(model) + 1
    weights = [sum((pi[x] for x in range(n) if model[x] == i), F(0)) for i in range(k)]
    qbar = [[sum((pi[x] * q[x][y] for x in range(n) for y in range(n)
                  if model[x] == i and model[y] == j), F(0)) / weights[i]
             for j in range(k)] for i in range(k)]
    p = mh(pi, q)
    ideal = mh(weights, qbar)
    c = [[sum((pi[x] * p[x][y] for x in range(n) for y in range(n)
               if model[x] == i and model[y] == j), F(0)) for j in range(k)] for i in range(k)]
    cap = [[min(weights[i] * qbar[i][j], weights[j] * qbar[j][i]) for j in range(k)] for i in range(k)]
    assert all(c[i][j] <= cap[i][j] for i in range(k) for j in range(k) if i != j)
    mean = sum((weights[i] * h[i] for i in range(k)), F(0))
    h = [F(x) - mean for x in h]
    f = [h[i] for i in model]
    fine_v, a = variance(pi, p, f)
    ideal_v, b = variance(weights, ideal, h)
    jb = [b[i] for i in model]
    capacity_loss = sum(((cap[i][j] - c[i][j]) * (b[i] - b[j]) ** 2
                         for i in range(k) for j in range(k)), F(0))
    memory_loss = 2 * energy(pi, p, [jb[x] - a[x] for x in range(n)])
    assert fine_v >= ideal_v >= 0
    assert capacity_loss >= 0 and memory_loss >= 0
    assert fine_v - ideal_v == capacity_loss + memory_loss
    assert energy(pi, p, jb) == sum((c[i][j] * (b[i] - b[j]) ** 2
                                    for i in range(k) for j in range(k)), F(0)) / 2
    # Independently construct the full posterior-proposal kernel and compare variances.
    qstar = [[qbar[model[x]][model[y]] * pi[y] / weights[model[y]]
              for y in range(n)] for x in range(n)]
    pstar = mh(pi, qstar)
    actual_ideal, _ = variance(pi, pstar, f)
    assert actual_ideal == ideal_v
    assert all(sum(pstar[x][y] for y in range(n) if model[y] == j)
               == ideal[model[x]][j] for x in range(n) for j in range(k))
    return {"fine_variance": str(fine_v), "ideal_variance": str(ideal_v),
            "capacity_loss": str(capacity_loss), "memory_loss": str(memory_loss)}


def symmetric_proposal(n, edges):
    q = [[F(0) for _ in range(n)] for _ in range(n)]
    for i, j, value in edges:
        q[i][j] = q[j][i] = value
    for i in range(n):
        q[i][i] = 1 - sum(q[i])
        assert q[i][i] >= 0
    return q


def main():
    rng = Random(20261129)
    tested = 0
    for sizes in [(2, 2), (1, 3), (2, 1, 2), (1, 2, 1, 2)]:
        model = [i for i, n in enumerate(sizes) for _ in range(n)]
        for _ in range(8):
            integers = [rng.randrange(1, 10) for _ in model]
            pi = [F(v, sum(integers)) for v in integers]
            q = []
            for _ in model:
                row = [rng.randrange(1, 10) for _ in model]
                q.append([F(v, sum(row)) for v in row])
            for h in [[F(i == j) for i in range(len(sizes))] for j in range(len(sizes))] + [
                    [F(rng.randrange(-5, 6)) for _ in sizes]]:
                analyze(pi, q, model, h)
                tested += 1
    pi, model = [F(1, 4)] * 4, [0, 0, 1, 1]
    q = symmetric_proposal(4, [(0, 1, F(1, 10)), (2, 3, F(1, 10)),
                              (0, 2, F(1, 10)), (0, 3, F(1, 10)),
                              (1, 2, F(1, 5)), (1, 3, F(1, 5))])
    memory = analyze(pi, q, model, [1, 0])
    assert F(memory["capacity_loss"]) == 0 and F(memory["memory_loss"]) > 0
    q = symmetric_proposal(4, [(0, 1, F(1, 4)), (2, 3, F(1, 4)),
                              (0, 2, F(1, 3)), (1, 3, F(1, 3))])
    transport = analyze(pi, q, model, [1, 0])
    assert F(transport["capacity_loss"]) == F(transport["memory_loss"]) == 0
    for numerator in range(1, 20):
        p = F(numerator, 20)
        weights = [p, 1 - p]
        ideal = mh(weights, [[F(0), F(1)], [F(1), F(0)]])
        actual, _ = variance(weights, ideal, [1 - p, -p])
        assert actual == p * (1 - p) * abs(1 - 2 * p)
    # A nonreversible aperiodic chain illustrates the necessary scope restriction.
    p = [[F(1, 10), F(9, 10), F(0)], [F(0), F(1, 10), F(9, 10)],
         [F(9, 10), F(0), F(1, 10)]]
    nonrev, _ = variance([F(1, 3)] * 3, p, [F(2, 3), F(-1, 3), F(-1, 3)])
    assert nonrev == F(2, 81) < F(2, 27)
    report = {"status": "PASS", "random_chain_statistic_certificates": tested,
              "random_chains": 32, "two_model_values": 19,
              "pure_memory_loss_example": memory,
              "nonindependent_optimal_transport_example": transport,
              "nonreversible_scope_example_variance": str(nonrev),
              "lean_compiled": False}
    destination = Path(__file__).with_name("results.json")
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
