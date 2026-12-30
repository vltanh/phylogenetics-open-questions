#!/usr/bin/env python3
"""Recover inheritance probabilities and arc lengths with exact certificates.

Input JSON uses parents, observed and distances as in infer_lengths.py.
The optional known_probabilities object maps hybrid indices to complete
probability vectors in parent order. For every remaining hybrid the solver
uses external witnesses and exact elimination. Deficient rank leaves
identifiability undecided.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

import infer_lengths as lengths


class CertificateUnavailable(ValueError):
    """The external-observation system does not have full column rank."""


def determinant(matrix):
    a = [list(row) for row in matrix]
    value = Q(1)
    for c in range(len(a)):
        pivot = next((r for r in range(c, len(a)) if a[r][c]), None)
        if pivot is None:
            return Q(0)
        if pivot != c:
            a[c], a[pivot] = a[pivot], a[c]
            value = -value
        value *= a[c][c]
        for r in range(c + 1, len(a)):
            scale = a[r][c] / a[c][c]
            for j in range(c + 1, len(a)):
                a[r][j] -= scale * a[c][j]
    return value


def solve_observed_system(matrix, target, k):
    """Return the unique vector and an independent subset of original rows."""
    a = [list(row) + [b] for row, b in zip(matrix, target)]
    origin = list(range(len(a)))
    rank = 0
    selected = []
    for c in range(k):
        pivot = next((r for r in range(rank, len(a)) if a[r][c]), None)
        if pivot is None:
            continue
        a[rank], a[pivot] = a[pivot], a[rank]
        origin[rank], origin[pivot] = origin[pivot], origin[rank]
        selected.append(origin[rank])
        scale = a[rank][c]
        a[rank] = [v / scale for v in a[rank]]
        for r in range(len(a)):
            if r != rank and a[r][c]:
                scale = a[r][c]
                a[r] = [v - scale * q for v, q in zip(a[r], a[rank])]
        rank += 1
    if any(not any(row[:k]) and row[k] for row in a):
        raise ValueError("Observed external-witness equations are inconsistent")
    if rank != k:
        raise CertificateUnavailable(f"External-witness rank is {rank}, but {k} is required")
    return [a[i][k] for i in range(k)], selected


def recover(parents, observed, distances, known=None):
    known = {} if known is None else known
    distances = [[lengths.rational(x) for x in row] for row in distances]
    dummy = [[] if not p else [Q(1, len(p)) for _ in p] for p in parents]
    for v, row in known.items():
        if type(v) is not int or not 0 <= v < len(parents) or len(parents[v]) < 2:
            raise ValueError("Specified probability vectors must refer to hybrid vertices")
        dummy[v] = [lengths.rational(a) for a in row]
    children = lengths.validate(parents, dummy, observed)
    m = len(observed)
    if len(distances) != m or any(len(row) != m for row in distances):
        raise ValueError("Distances must be a square matrix indexed by observed")
    if any(distances[i][i] for i in range(m)):
        raise ValueError("Distance diagonal must be zero")
    if any(distances[i][j] != distances[j][i] for i in range(m) for j in range(m)):
        raise ValueError("Distances must be symmetric")
    index = {v: i for i, v in enumerate(observed)}
    root = index[0]

    def K(u, v):
        i, j = index[u], index[v]
        return (distances[root][i] + distances[root][j] - distances[i][j]) / 2

    ancestors = [set() for _ in parents]
    for v, pp in enumerate(parents):
        for p in pp:
            ancestors[v] |= ancestors[p] | {p}
    witness = list(range(len(parents)))
    for v in reversed(range(len(parents))):
        if v not in index:
            witness[v] = witness[next(c for c in children[v] if len(parents[c]) == 1)]
    probability = [list(row) for row in dummy]
    certificates = []
    for h, pp in enumerate(parents):
        if len(pp) < 2 or h in known:
            continue
        external = [z for z in observed
                    if all(z != p and p not in ancestors[z] for p in pp)]
        rows = [None] + external
        matrix = [[Q(1)] * len(pp)] + [[K(z, witness[p]) for p in pp] for z in external]
        target = [Q(1)] + [K(z, witness[h]) for z in external]
        try:
            alpha, selected = solve_observed_system(matrix, target, len(pp))
        except CertificateUnavailable as error:
            raise CertificateUnavailable(f"Hybrid {h}: {error}") from error
        if any(a <= 0 for a in alpha) or sum(alpha) != 1:
            raise ValueError(f"Hybrid {h}: inferred inheritance is outside the positive simplex")
        probability[h] = alpha
        chosen_matrix = [matrix[i] for i in selected]
        det = determinant(chosen_matrix)
        if not det:
            raise ArithmeticError("Internal error: selected rows do not form a nonsingular matrix")
        certificates.append({"hybrid": h, "parents": pp,
                             "selected_rows": [rows[i] for i in selected],
                             "matrix_determinant": str(det),
                             "external_observation_count": len(external)})
    weights, residual, _ = lengths.recover(parents, probability, observed, distances)
    return probability, weights, residual, certificates


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text(), parse_float=Q)
    given = data.get("known_probabilities", {})
    if not isinstance(given, dict) or any(str(int(k)) != k for k in given):
        raise ValueError("known_probabilities needs canonical integer keys")
    known = {int(k): row for k, row in given.items()}
    distances = [[lengths.rational(x) for x in row] for row in data["distances"]]
    try:
        probability, weights, residual, certificates = recover(
            data["parents"], data["observed"], distances, known)
    except CertificateUnavailable as error:
        print(json.dumps({"certificate_available": False, "reason": str(error)}, indent=2))
        raise SystemExit(2)
    print(json.dumps({"certificate_available": True,
                      "probability": [list(map(str, row)) for row in probability],
                      "incoming_weights": list(map(str, weights)),
                      "maximum_distance_residual": str(residual),
                      "nonnegative_weights": all(w >= 0 for w in weights),
                      "exact_model_fit": residual == 0 and all(w >= 0 for w in weights),
                      "specified_hybrids": sorted(known),
                      "inheritance_certificates": certificates}, indent=2))


if __name__ == "__main__":
    main()
