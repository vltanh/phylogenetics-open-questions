#!/usr/bin/env python3
"""Unequal-rate distance initialization on a fixed unrooted topology."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
import json
from math import isfinite, log, sqrt
from pathlib import Path
import re

import numpy as np
from scipy.optimize import brentq, nnls


class GammaRates:
    def __init__(self, shape, invariant=0.0):
        if not isfinite(shape) or shape <= 0 or not 0 <= invariant < 1:
            raise ValueError("gamma shape must be positive and invariant fraction in [0,1)")
        self.shape = shape
        self.floor = invariant
        self.variable = 1.0 - invariant

    def inverse_and_slope(self, y):
        u = (y - self.floor) / self.variable
        exponent = -np.log(u) / self.shape
        return -self.variable * self.shape * np.expm1(exponent), np.exp(exponent) / u

    def transform(self, x):
        return self.floor + self.variable * np.exp(
            -self.shape * np.log1p(-x / (self.variable * self.shape)))


class InverseGaussianRates:
    def __init__(self, shape, invariant=0.0):
        if not isfinite(shape) or shape <= 0 or not 0 <= invariant < 1:
            raise ValueError("inverse Gaussian shape must be positive and invariant fraction in [0,1)")
        self.shape = shape
        self.floor = invariant
        self.variable = 1.0 - invariant

    def inverse_and_slope(self, y):
        u = (y - self.floor) / self.variable
        z = np.log(u)
        return self.variable * z * (1 - z / (2 * self.shape)), (1 - z / self.shape) / u

    def transform(self, x):
        z = 2 * x / (self.variable * self.shape)
        exponent = self.shape * z / (1 + np.sqrt(1 - z))
        return self.floor + self.variable * np.exp(exponent)


class DiscreteRates:
    def __init__(self, classes):
        values = np.asarray(classes, dtype=float)
        if values.ndim != 2 or values.shape[1] != 2 or not np.all(np.isfinite(values)) or np.any(values < 0):
            raise ValueError("discrete classes are [probability, rate] pairs with nonnegative entries")
        weight, rate = values.T
        positive = weight > 0
        if not np.any(positive):
            raise ValueError("at least one class must have positive probability")
        self.weight = weight[positive] / weight[positive].sum()
        rate = rate[positive]
        scale = self.weight @ rate
        if not isfinite(scale) or scale <= 0:
            raise ValueError("rate law must have a positive finite mean")
        self.rate = rate / scale
        self.floor = float(self.weight[self.rate == 0].sum())

    def transform(self, x):
        return np.exp(np.asarray(x)[..., None] * self.rate) @ self.weight

    def inverse_and_slope(self, y):
        if y >= 1:
            return 0.0, 1.0
        # Subtract the invariant mass first to avoid cancellation near the floor.
        positive = self.rate > 0
        rates, weights = self.rate[positive], self.weight[positive]
        goal = y - self.floor

        def difference(x):
            return float(np.exp(x * rates) @ weights - goal)

        lower = -1.0
        while difference(lower) > 0:
            lower *= 2
            if not isfinite(lower):
                raise ArithmeticError("could not bracket the inverse within floating-point range")
        x = brentq(difference, lower, 0.0, xtol=1e-14)
        derivative = np.exp(x * rates) @ (weights * rates)
        return x, 1.0 / derivative


def rate_law(config):
    kind = config["type"]
    if kind == "gamma":
        return GammaRates(config["shape"], config.get("invariant", 0))
    if kind == "inverse_gaussian":
        return InverseGaussianRates(config["shape"], config.get("invariant", 0))
    if kind == "constant":
        return DiscreteRates([(1, 1)])
    if kind == "discrete":
        return DiscreteRates(config["classes"])
    raise ValueError("unknown rate law type")


def stationary_basis(pi):
    v = np.sqrt(pi)
    householder = v.copy()
    householder[0] += 1
    householder /= np.linalg.norm(householder)
    return (np.eye(len(pi)) - 2 * np.outer(householder, householder))[:, 1:]


def frequency_radius(sites, pairs, risk):
    return (1 + sqrt(log(pairs / risk))) / sqrt(sites)


def corrected_distance(frequency, pi, law, frequency_error, floor=None):
    if frequency_error < 0 or not isfinite(frequency_error):
        raise ValueError("frequency error radius must be nonnegative and finite")
    basis = stationary_basis(pi)
    scale = np.sqrt(pi)
    sym = (frequency + frequency.T) / 2
    normalized = sym / np.outer(scale, scale)
    block = basis.T @ normalized @ basis
    spectrum, eigenvectors = np.linalg.eigh(block)
    spectral_error = frequency_error / min(pi)
    lower = min(1.0, float(spectrum[0]) - spectral_error)
    if floor is not None:
        if not law.floor < floor <= 1:
            raise ValueError("supplied model spectral floor must lie above invariant mass and at most one")
        lower = max(lower, floor)
    if lower <= law.floor:
        return {"accepted": False, "lower_spectrum": lower, "reason": "uncertified rate-law inverse"}
    clipped = np.clip(spectrum, lower, 1.0)
    weights = basis.T @ (pi[:, None] * basis)
    weighted_diagonal = np.diag(eigenvectors.T @ weights @ eigenvectors)
    inverse = [law.inverse_and_slope(float(y))[0] for y in clipped]
    corrected = -weighted_diagonal @ inverse
    _, lipschitz = law.inverse_and_slope(lower)
    distance_error = np.linalg.norm(weights, "fro") * spectral_error * lipschitz
    if not isfinite(corrected) or not isfinite(distance_error):
        return {"accepted": False, "lower_spectrum": lower, "reason": "numeric inverse range"}
    return {"accepted": True, "distance": float(max(0.0, corrected)),
            "radius": float(distance_error), "lower_spectrum": lower}


def path_design(edges, taxa):
    graph = defaultdict(list)
    seen_edges = set()
    for index, (u, v) in enumerate(edges):
        edge = frozenset((u, v))
        if u == v or edge in seen_edges:
            raise ValueError("tree edges must be distinct and have different endpoints")
        seen_edges.add(edge)
        graph[u].append((v, index))
        graph[v].append((u, index))
    if len(taxa) < 3 or set(taxa) != {v for v, row in graph.items() if len(row) == 1}:
        raise ValueError("taxa must be exactly the leaf labels, with at least three leaves")
    if len(edges) != len(graph) - 1 or any(len(row) == 2 for row in graph.values()):
        raise ValueError("expected a fixed tree with degree-two vertices already suppressed")
    pairs = list(combinations(taxa, 2))
    row_for = {pair: i for i, pair in enumerate(pairs)}
    matrix = np.zeros((len(pairs), len(edges)))
    for i, start in enumerate(taxa):
        paths = {start: ()}
        queue = [start]
        for u in queue:
            for v, edge in graph[u]:
                if v not in paths:
                    paths[v] = (*paths[u], edge)
                    queue.append(v)
        if len(paths) != len(graph):
            raise ValueError("tree must be connected")
        for end in taxa[i + 1:]:
            matrix[row_for[start, end], list(paths[end])] = 1
    return pairs, matrix, graph


def weighted_fit(design, distances, radii, weights):
    weighted = np.sqrt(weights)[:, None] * design
    left, spectrum, right = np.linalg.svd(weighted, full_matrices=False)
    if len(spectrum) == 0:
        return None
    tolerance = np.finfo(float).eps * max(weighted.shape) * spectrum[0]
    rank = int(np.count_nonzero(spectrum > tolerance))
    if rank != design.shape[1]:
        return None
    inverse = (right.T / spectrum) @ left.T
    root_weights = np.sqrt(weights)
    transformed = root_weights * distances
    unconstrained = inverse @ transformed
    solution = unconstrained if min(unconstrained) >= 0 else nnls(weighted, transformed)[0]
    radius = np.linalg.norm(inverse, axis=1) * np.linalg.norm(root_weights * radii)
    if min(unconstrained) >= 0:
        radius = np.minimum(radius, np.abs(inverse) @ (root_weights * radii))
    return solution, radius


def newick(graph, lengths):
    root = next(v for v, row in graph.items() if len(row) > 1)
    parent = {root: None}
    order = [root]
    for v in order:
        for child, _ in graph[v]:
            if child != parent[v]:
                parent[child] = v
                order.append(child)
    text = {}
    for v in reversed(order):
        if len(graph[v]) == 1:
            label = str(v)
            text[v] = label if re.fullmatch(r"[A-Za-z0-9_.-]+", label) else "'" + label.replace("'", "''") + "'"
        else:
            text[v] = "(" + ",".join(f"{text[u]}:{float(lengths[e]):.17g}"
                                      for u, e in graph[v] if u != parent[v]) + ")"
    return text[root] + ";"


def initialize(edges, alignment, stationary, rates, *, alphabet="ACGT", risk=0.05, weights=None, spectral_floor=None):
    pi = np.asarray(stationary, dtype=float)
    if len(alphabet) < 2 or len(alphabet) != len(set(alphabet)) or len(pi) != len(alphabet):
        raise ValueError("alphabet and stationary vector must have matching state counts")
    if not np.all(np.isfinite(pi)) or np.any(pi <= 0) or not np.isclose(pi.sum(), 1.0, atol=1e-13, rtol=0):
        raise ValueError("stationary frequencies must be positive and sum to one")
    if not 0 < risk < 1:
        raise ValueError("risk must be in (0,1)")
    pi = pi / pi.sum()
    taxa = sorted(alignment)
    pairs, design, graph = path_design(edges, taxa)
    if len({len(row) for row in alignment.values()}) != 1:
        raise ValueError("aligned sequences must have a common length")
    sites = len(alignment[taxa[0]])
    if sites == 0:
        raise ValueError("alignment must contain at least one complete site")
    encoding = {a: i for i, a in enumerate(alphabet)}
    try:
        states = {name: np.fromiter((encoding[a] for a in alignment[name]), dtype=np.intp)
                  for name in taxa}
    except KeyError as exc:
        raise ValueError("unknown or missing states are outside this complete-site input") from exc
    law = rate_law(rates)
    all_weights = {tuple(sorted((a, b))): float(value) for a, b, value in (weights or [])}
    if set(all_weights) - set(pairs) or any(not isfinite(w) or w <= 0 for w in all_weights.values()):
        raise ValueError("pair weights must be finite and positive for specified taxon pairs")
    base_radius = frequency_radius(sites, len(pairs), risk)
    results, accepted = [], []
    k = len(alphabet)
    for row, (a, b) in enumerate(pairs):
        frequency = np.bincount(states[a] * k + states[b], minlength=k*k).reshape((k, k)) / sites
        result = corrected_distance(frequency, pi, law, base_radius, spectral_floor)
        result["pair"] = [a, b]
        results.append(result)
        if result["accepted"]:
            accepted.append(row)
    fit = weighted_fit(design[accepted],
                       np.array([results[i]["distance"] for i in accepted]),
                       np.array([results[i]["radius"] for i in accepted]),
                       np.array([all_weights.get(pairs[i], 1) for i in accepted]))
    report = {"risk": risk, "sites": sites, "pairs_used": len(accepted),
              "joint_frequency_radius": base_radius, "pair_estimates": results}
    if fit is None:
        report["status"] = "rank_deficient"
        return report
    branches, errors = fit
    report.update({
        "status": "ok",
        "branches": [
            {"edge": edge, "estimate": float(x), "radius": float(r),
             "interval": [float(max(0, x-r)), float(x+r)], "certified_positive": bool(x > r)}
            for edge, x, r in zip(edges, branches, errors)
        ],
        "newick": newick(graph, branches),
    })
    return report


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    print(json.dumps(initialize(**data), indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
