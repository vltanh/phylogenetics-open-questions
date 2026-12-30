#!/usr/bin/env python3
"""Recover normal-network arc lengths from rooted tree-average distances.

In the JSON input, parents[v] is a list of parent indices (all < v), probability[v]
contains corresponding positive inheritance probabilities, observed is a list
including 0, and distances is its square distance matrix. Exact rational
arithmetic accepts integers, decimals, and strings such as "2/3".
"""
from __future__ import annotations
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path


def rational(x):
    return Q(str(x))


def validate(parents, probability, observed):
    n = len(parents)
    if not n or parents[0] or 0 not in observed:
        raise ValueError("Vertex 0 must be the observed root with no parents")
    if any(type(v) is not int for v in observed):
        raise ValueError("Observed vertices must be integer indices")
    if len(set(observed)) != len(observed) or not set(observed) <= set(range(n)):
        raise ValueError("Observed vertices must be distinct valid indices")
    if len(probability) != n:
        raise ValueError("One probability list is required per vertex")
    ancestors = [set() for _ in range(n)]
    children = [[] for _ in range(n)]
    for v in range(n):
        if v and not parents[v]:
            raise ValueError(f"Vertex {v} has no parent")
        if len(set(parents[v])) != len(parents[v]):
            raise ValueError(f"Vertex {v} repeats a parent")
        if len(parents[v]) != len(probability[v]):
            raise ValueError(f"Parent/probability lengths differ at {v}")
        if v and (any(a <= 0 for a in probability[v]) or sum(probability[v]) != 1):
            raise ValueError(f"Positive probabilities summing exactly to one required at {v}")
        for p in parents[v]:
            if type(p) is not int or not 0 <= p < v:
                raise ValueError(f"Parents must precede their child: {p} -> {v}")
            ancestors[v] |= ancestors[p] | {p}
            children[p].append(v)
        for p in parents[v]:
            for q in parents[v]:
                if p != q and p in ancestors[q]:
                    raise ValueError(f"Shortcut at {v}: parent {p} is an ancestor of parent {q}")
    observed = set(observed)
    for v in range(n):
        if v in observed:
            continue
        if not any(len(parents[c]) == 1 for c in children[v]):
            raise ValueError(f"Unobserved vertex {v} lacks a normal child")
        if len(parents[v]) == 1 and len(children[v]) < 2:
            raise ValueError(f"Unobserved normal vertex {v} is unary")
    return children


def covariance(parents, probability, weights):
    n = len(parents)
    K = [[Q(0) for _ in range(n)] for _ in range(n)]
    for v in range(n):
        K[v][v] = weights[v] + sum(a * K[p][p] for p, a in zip(parents[v], probability[v]))
        for u in range(v):
            K[u][v] = K[v][u] = sum(a * K[u][p] for p, a in zip(parents[v], probability[v]))
    return K


def distances_from_covariance(K, observed):
    return [[K[u][u] + K[v][v] - 2 * K[u][v] for v in observed] for u in observed]


def recover(parents, probability, observed, distances):
    probability = [[rational(a) for a in row] for row in probability]
    distances = [[rational(x) for x in row] for row in distances]
    children = validate(parents, probability, observed)
    m = len(observed)
    if len(distances) != m or any(len(row) != m for row in distances):
        raise ValueError("Distances must be a square matrix indexed by observed")
    if any(distances[i][i] != 0 for i in range(m)):
        raise ValueError("Distance diagonal must be zero")
    if any(distances[i][j] != distances[j][i] for i in range(m) for j in range(m)):
        raise ValueError("Distances must be symmetric")
    idx = {v: i for i, v in enumerate(observed)}
    root = idx[0]
    def K(u, v):
        i, j = idx[u], idx[v]
        return (distances[root][i] + distances[root][j] - distances[i][j]) / 2
    witness = list(range(len(parents)))
    for v in reversed(range(len(parents))):
        if v not in idx:
            c = next(c for c in children[v] if len(parents[c]) == 1)
            witness[v] = witness[c]
    height = [None] * len(parents)
    for v in range(len(parents)):
        if v in idx:
            height[v] = distances[root][idx[v]]
        elif len(parents[v]) == 1:
            normal = [c for c in children[v] if len(parents[c]) == 1]
            if len(normal) >= 2:
                a, b = normal[:2]
                height[v] = K(witness[a], witness[b])
            else:
                h = next(c for c in children[v] if len(parents[c]) >= 2)
                pv = parents[h].index(v)
                cross = sum(a * K(witness[v], witness[q])
                            for q, a in zip(parents[h], probability[h]) if q != v)
                height[v] = (K(witness[v], witness[h]) - cross) / probability[h][pv]
    for v in range(1, len(parents)):
        if height[v] is None:
            height[v] = sum(a * height[p] for p, a in zip(parents[v], probability[v]))
    weights = [Q(0) if len(parents[v]) != 1 else height[v] - height[parents[v][0]]
               for v in range(len(parents))]
    reconstructed = distances_from_covariance(covariance(parents, probability, weights), observed)
    residual = max((abs(distances[i][j] - reconstructed[i][j]) for i in range(m) for j in range(m)), default=Q(0))
    return weights, residual, witness


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("input", type=Path)
    args = ap.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Q)
    probs = [[rational(x) for x in row] for row in data["probability"]]
    distances = [[rational(x) for x in row] for row in data["distances"]]
    weights, residual, witness = recover(data["parents"], probs, data["observed"], distances)
    print(json.dumps({"incoming_weights": list(map(str, weights)),
                      "maximum_distance_residual": str(residual),
                      "normal_path_witnesses": witness,
                      "nonnegative_weights": all(w >= 0 for w in weights),
                      "exact_model_fit": residual == 0 and all(w >= 0 for w in weights)}, indent=2))


if __name__ == "__main__":
    main()
