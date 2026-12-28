#!/usr/bin/env python3
"""Exact capped-RF Bayes estimation from a finite rational posterior.

Input JSON: {"taxa": ["a", ...], "trees": [
  {"weight": "1/3", "splits": [["a","b"], ...]}, ...]}.
Weights need not sum to one; reported risks are normalized automatically.
Each split lists either side. Trivial splits are ignored. Multifurcations allowed.
Use --cap K in Huggins et al.'s HALF-symmetric-difference convention.
No statistical independence assumption on the posterior sample is used.
"""

from __future__ import annotations
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path


def compatible(a: int, b: int) -> bool:
    return not (a & b) or a & b == a or a & b == b


def feasible(tree: frozenset[int]) -> bool:
    return all(compatible(a, b) for a, b in combinations(tree, 2))


def distance(a: frozenset[int], b: frozenset[int]) -> int:
    """Raw D = 2 d_RF."""
    return len(a ^ b)


def load_input(path: str):
    doc = json.loads(Path(path).read_text())
    taxa = doc["taxa"]
    if len(taxa) < 4 or len(set(taxa)) != len(taxa):
        raise ValueError("At least four distinct taxa are required")
    index = {x: i for i, x in enumerate(taxa)}
    full = (1 << len(taxa)) - 1
    weights = {}
    for entry in doc["trees"]:
        weight = Q(str(entry.get("weight", 1)))
        if weight < 0:
            raise ValueError("Negative posterior weight")
        if not weight:
            continue
        splits = set()
        for side in entry["splits"]:
            if len(set(side)) != len(side):
                raise ValueError("A split side repeats a taxon")
            mask = sum(1 << index[x] for x in side)
            if mask & 1:
                mask ^= full
            if 2 <= mask.bit_count() <= len(taxa) - 2:
                splits.add(mask)
        tree = frozenset(splits)
        if not feasible(tree):
            raise ValueError("Incompatible input split system")
        weights[tree] = weights.get(tree, Q(0)) + weight
    if not weights:
        raise ValueError("Posterior has zero total weight")
    trees = list(weights)
    total = sum(weights.values(), Q(0))
    return taxa, trees, [weights[t] / total for t in trees]


def consensus(trees, weights, indices):
    mass = sum((weights[i] for i in indices), Q(0))
    counts = {}
    for i in indices:
        for split in trees[i]:
            counts[split] = counts.get(split, Q(0)) + weights[i]
    majority = frozenset(s for s, w in counts.items() if 2 * w > mass)
    cost = sum((min(w, mass - w) for w in counts.values()), Q(0))
    ties = frozenset(s for s, w in counts.items() if 2 * w == mass)
    return majority, cost, mass, ties


def risk(tree, trees, weights, cap):
    return sum((w * min(Q(distance(tree, t)), cap) for t, w in zip(trees, weights)), Q(0))


def all_cliques(trees, cap):
    """Every nonempty clique exactly once; maximal cliques alone are insufficient."""
    m = len(trees)
    adjacent = [{j for j in range(i + 1, m)
                 if distance(trees[i], trees[j]) < 2 * cap} for i in range(m)]

    def visit(prefix, available):
        for k, i in enumerate(available):
            out = prefix + (i,)
            yield out
            later = [j for j in available[k + 1:] if j in adjacent[i]]
            yield from visit(out, later)

    yield from visit((), list(range(m)))


def solve_cliques(trees, weights, cap):
    """Return canonical strict-majority optimizers and retained-set certificates."""
    if cap <= 0:
        raise ValueError("Cap must be strictly positive")
    best = None
    winners = {}
    retained = []
    count = 0
    for indices in all_cliques(trees, cap):
        count += 1
        tree, cost, mass, ties = consensus(trees, weights, indices)
        line = cost + cap * (1 - mass)
        if best is None or line < best:
            best, winners, retained = line, {}, []
        if line == best:
            winners[tree] = True
            retained.append({"indices": list(indices), "mass": str(mass),
                             "median_cost_raw": str(cost),
                             "strict": sorted(tree), "ties": sorted(ties)})
    # At the minimizing retained line, the true capped risk equals that line.
    assert all(risk(t, trees, weights, cap) == best for t in winners)
    return {"risk_raw": best, "trees": list(winners),
            "retained_certificates": retained, "enumerated_cliques": count}


def solve_radius(trees, weights, cap):
    """Enumerate every optimizer, including all compatible 50%-tie refinements."""
    if cap <= 0:
        raise ValueError("Cap must be strictly positive")
    observed = sorted(set().union(*trees))
    radius = (cap.numerator - 1) // cap.denominator  # largest integer strictly below cap
    radius = min(radius, len(observed))
    seen = set()
    best, winners = None, []
    for base in trees:
        for size in range(radius + 1):
            for changes in combinations(observed, size):
                tree = base ^ frozenset(changes)
                if tree in seen:
                    continue
                seen.add(tree)
                if not feasible(tree):
                    continue
                score = risk(tree, trees, weights, cap)
                if best is None or score < best:
                    best, winners = score, [tree]
                elif score == best:
                    winners.append(tree)
    return {"risk_raw": best, "trees": winners, "enumerated_candidates": len(seen)}


def cap_path(trees, weights):
    """Exact lower envelope for every positive cap, using rational intersections.

    A regime lists all optimal retained lines on its open interval. At a boundary,
    evaluate all lines: further ties can occur. Complexity is exponential in the
    number of distinct posterior trees, not a practical claim for large samples.
    """
    best_per_mass = {}
    m = len(trees)
    for bits in range(1, 1 << m):
        indices = tuple(i for i in range(m) if bits >> i & 1)
        tree, cost, mass, ties = consensus(trees, weights, indices)
        item = (cost, indices, tree, ties)
        if mass not in best_per_mass or cost < best_per_mass[mass][0]:
            best_per_mass[mass] = (cost, [item])
        elif cost == best_per_mass[mass][0]:
            best_per_mass[mass][1].append(item)
    lines = [(1 - mass, cost, mass, items)
             for mass, (cost, items) in best_per_mass.items()]
    # Decreasing slopes: the lower envelope moves to smaller slopes as cap grows.
    lines.sort(key=lambda x: x[0], reverse=True)
    hull = []
    for line in lines:
        start = None
        while hull:
            old, old_start = hull[-1]
            start = (line[1] - old[1]) / (old[0] - line[0])
            if old_start is None or start > old_start:
                break
            hull.pop()
        if not hull:
            start = None
        hull.append((line, start))
    regimes = []
    for i, (line, start) in enumerate(hull):
        stop = hull[i + 1][1] if i + 1 < len(hull) else None
        if stop is not None and stop <= 0:
            continue
        left = max(Q(0), start) if start is not None else Q(0)
        regimes.append({"cap_raw_left": str(left),
                        "cap_raw_right": str(stop) if stop is not None else None,
                        "slope": str(line[0]), "intercept_raw": str(line[1]),
                        "retained_mass": str(line[2]),
                        "trees": [sorted(item[2]) for item in line[3]]})
    return regimes


def encode_tree(tree, taxa):
    return [[taxon for i, taxon in enumerate(taxa) if split >> i & 1]
            for split in sorted(tree)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--cap", default="1", help="cap K for d_RF=D/2, exact rational")
    parser.add_argument("--method", choices=["cliques", "radius"], default="cliques")
    parser.add_argument("--path", action="store_true", help="also compute the complete cap path")
    args = parser.parse_args()
    taxa, trees, weights = load_input(args.input)
    cap = 2 * Q(args.cap)
    result = (solve_cliques if args.method == "cliques" else solve_radius)(trees, weights, cap)
    result["risk"] = str(result.pop("risk_raw") / 2)
    result["cap"] = args.cap
    result["distance_convention"] = "half split symmetric difference"
    result["trees"] = [encode_tree(t, taxa) for t in result["trees"]]
    result["taxa"] = taxa
    if args.path:
        result["cap_path_raw_D"] = cap_path(trees, weights)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
