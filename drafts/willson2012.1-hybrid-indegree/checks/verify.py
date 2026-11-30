#!/usr/bin/env python3
"""Exact checks of the polynomial recurrence, inverse, and nonbinary examples."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import importlib.util
import json
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("infer_lengths", root / "infer_lengths.py")
mod = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mod)


def enumeration(parents, probability, weights):
    n = len(parents)
    result = [[Q(0) for _ in range(n)] for _ in range(n)]
    for choices in product(*(range(len(parents[v])) for v in range(1, n))):
        selected = [None] + [parents[v][choices[v-1]] for v in range(1, n)]
        mass = Q(1)
        paths = [set() for _ in range(n)]
        for v in range(1, n):
            mass *= probability[v][choices[v-1]]
            paths[v] = paths[selected[v]] | {v}
        for u in range(n):
            for v in range(n):
                result[u][v] += mass * sum(weights[e] for e in paths[u] & paths[v])
    return result


def check(parents, probability, observed, weights, enumerate_trees=True):
    mod.validate(parents, probability, observed)
    K = mod.covariance(parents, probability, weights)
    if enumerate_trees:
        assert K == enumeration(parents, probability, weights)
    D = mod.distances_from_covariance(K, observed)
    inferred, residual, _ = mod.recover(parents, probability, observed, D)
    assert inferred == weights and residual == 0
    return D


def star(k):
    # Root, k parent vertices, the hybrid, k parent witnesses, hybrid witness.
    h = k + 1
    parents = [[]] + [[0] for _ in range(k)] + [list(range(1, k+1))]
    parents += [[i] for i in range(1, k+1)] + [[h]]
    probability = [[]] + [[Q(1)] for _ in range(k)]
    probability += [[Q(i, k*(k+1)//2) for i in range(1, k+1)]]
    probability += [[Q(1)] for _ in range(k+1)]
    observed = [0] + list(range(k+2, 2*k+3))
    weights = [Q(0)] + [Q(i, 3) for i in range(1, k+1)] + [Q(0)]
    weights += [Q(i+2, 5) for i in range(k)] + [Q(7, 4)]
    return parents, probability, observed, weights


def main():
    for k in range(2, 31):
        check(*star(k))
    parents = [[], [0], [0], [0], [1,2,3], [4], [1], [2], [3], [0], [5,9], [5], [9], [10], [4]]
    probability = [[] if not p else [Q(1,len(p)) for _ in p] for p in parents]
    observed = [0,6,7,8,11,12,13,14]
    weights = [Q(0) if len(p) != 1 else Q(v+2,7) for v,p in enumerate(parents)]
    D = check(parents, probability, observed, weights)
    data = {"parents":parents, "probability":[list(map(str,row)) for row in probability],
            "observed":observed, "distances":[list(map(str,row)) for row in D]}
    (root / "checks/example.json").write_text(json.dumps(data,indent=2)+"\n")
    # Unknown probabilities: preserve products alpha_i * parent_stem_i.
    p, a, obs, w = star(3)
    D0 = check(p,a,obs,w)
    beta = [Q(1,5),Q(3,10),Q(1,2)]
    w1 = list(w)
    for i in range(1,4):
        witness = 4+i
        w1[i] = a[4][i-1]*w[i]/beta[i-1]
        w1[witness] = w[i]+w[witness]-w1[i]
        assert w1[i] > 0 and w1[witness] > 0
    a1 = [list(row) for row in a]
    a1[4] = beta
    assert a1 != a and w1 != w
    assert check(p,a1,obs,w1) == D0
    print("Exact verification passed: 29 indegrees, an interacting network with hybrid outdegree two, and an unknown-inheritance fiber.")


if __name__ == '__main__':
    main()
    subprocess.run([sys.executable, str(root / "checks/verify_unknown.py")], check=True)
