#!/usr/bin/env python3
"""Exact rational reproducer for the ultrametric PAM stopping certificate.

No numerical optimizer, floating-point comparisons, or external dependency is used.
The Lean source states the theorem for every finite hierarchy; compilation status is
recorded in the README. These checks independently compare a direct distance matrix with the laminar formula and all feasible competitors.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations
import json
import random


@dataclass(frozen=True)
class Node:
    height: Q
    leaves: tuple[int, ...]
    children: tuple = ()


def random_tree(leaves, rng):
    if len(leaves) == 1:
        return Node(Q(0), tuple(leaves))
    p = rng.randrange(1, len(leaves))
    left, right = random_tree(leaves[:p], rng), random_tree(leaves[p:], rng)
    return Node(max(left.height, right.height) + Q(rng.randrange(0, 5)),
                tuple(leaves), (left, right))


def distance_matrix(tree):
    n = len(tree.leaves)
    dist = [[Q(0) for _ in range(n)] for _ in range(n)]

    def visit(t):
        if t.children:
            left, right = t.children
            for x in left.leaves:
                for y in right.leaves:
                    dist[x][y] = dist[y][x] = t.height
            visit(left)
            visit(right)

    visit(tree)
    return dist


def objective(dist, mass, selected):
    if not selected:
        raise ValueError("ADCL requires at least one selected reference")
    return sum((w * min(dist[i][j] for j in selected)
                for i, w in enumerate(mass)), Q(0))


def coverage(tree, mass, selected, parent_height=None):
    if parent_height is None:
        parent_height = tree.height
    weight = (parent_height - tree.height) * sum(mass[i] for i in tree.leaves)
    result = weight if selected.intersection(tree.leaves) else Q(0)
    for child in tree.children:
        result += coverage(child, mass, selected, tree.height)
    return result


def validate_instance(dist, mass, selected):
    """Check the hypotheses required for a rigorous global-gap certificate."""
    n = len(dist)
    if len(mass) != n or any(len(row) != n for row in dist):
        raise ValueError("The distance matrix must be square and match the mass vector")
    if not selected or any(not isinstance(i, int) or not 0 <= i < n for i in selected):
        raise ValueError("Select a nonempty subset of the leaf indices")
    if any(not isinstance(x, (int, Q)) for row in dist for x in row):
        raise TypeError("Use integers or Fraction distances for an exact certificate")
    if any(not isinstance(x, (int, Q)) for x in mass):
        raise TypeError("Use integers or Fraction masses for an exact certificate")
    if any(x < 0 for x in mass):
        raise ValueError("Leaf masses must be nonnegative")
    if any(dist[i][j] < 0 or dist[i][j] != dist[j][i]
           for i in range(n) for j in range(n)) or any(dist[i][i] != 0 for i in range(n)):
        raise ValueError("Distances must be nonnegative, symmetric, and zero on the diagonal")
    if any(dist[i][k] > max(dist[i][j], dist[j][k])
           for i in range(n) for j in range(n) for k in range(n)):
        raise ValueError("The global-gap certificate requires ultrametric distances")


def certificate(dist, mass, selected):
    """Exhaustively check the actual one-swap neighborhood and report its global gap bound."""
    selected = frozenset(selected)
    validate_instance(dist, mass, selected)
    current = objective(dist, mass, selected)
    epsilon = Q(0)
    best_swap = None
    for old in sorted(selected):
        for new in range(len(dist)):
            if new in selected:
                continue
            candidate = (selected - {old}) | {new}
            gain = current - objective(dist, mass, candidate)
            if gain > epsilon:
                epsilon = gain
                best_swap = (old, new)
    return {"cost": current, "max_gain": epsilon,
            "gap_bound": len(selected) * epsilon, "best_swap": best_swap}


def pam(dist, mass, selected):
    """Strict best-swap descent; the returned zero-gap certificate proves optimality."""
    selected = frozenset(selected)
    steps = 0
    while True:
        cert = certificate(dist, mass, selected)
        if cert["best_swap"] is None:
            return selected, cert, steps
        old, new = cert["best_swap"]
        selected = (selected - {old}) | {new}
        steps += 1


def verify():
    rng = random.Random(20261129)
    checked_sets = checked_comparisons = checked_instances = 0
    for n in range(2, 9):
        for trial in range(3):
            tree = random_tree(list(range(n)), rng)
            mass = [Q(rng.randrange(0, 7)) for _ in range(n)]
            if sum(mass) == 0:
                mass[0] = Q(1)
            mass = [x / sum(mass) for x in mass]
            dist = distance_matrix(tree)
            checked_instances += 1
            assert all(dist[i][k] <= max(dist[i][j], dist[j][k])
                       for i in range(n) for j in range(n) for k in range(n))
            for k in range(1, n + 1):
                sets = [frozenset(s) for s in combinations(range(n), k)]
                costs = {s: objective(dist, mass, s) for s in sets}
                optimum = min(costs.values())
                for selected in sets:
                    checked_sets += 1
                    assert costs[selected] == tree.height - coverage(tree, mass, selected)
                    cert = certificate(dist, mass, selected)
                    assert costs[selected] - optimum <= cert["gap_bound"]
                    for other in sets:
                        checked_comparisons += 1
                        r = len(selected - other)
                        assert costs[selected] <= costs[other] + r * cert["max_gain"]
                    if cert["max_gain"] == 0:
                        assert costs[selected] == optimum
                result, cert, _ = pam(dist, mass, sets[0])
                assert cert["cost"] == optimum
                assert cert["gap_bound"] == 0
    report = {"instances": checked_instances, "selections": checked_sets,
              "competitor_comparisons": checked_comparisons,
              "arithmetic": "exact Fraction", "status": "passed"}
    print(json.dumps(report, indent=2))



def placement_objective(dist, placements, selected):
    """Sum actual point-to-leaf distances for (anchor, height, mass) triples."""
    if not selected:
        raise ValueError("Select at least one reference leaf")
    return sum((mass * min(max(Q(radius), dist[anchor][j]) - Q(radius)/2
                           for j in selected)
                for anchor, radius, mass in placements), Q(0))


def placement_certificate(dist, placements, selected):
    placements = tuple(placements)
    selected = frozenset(selected)
    validate_instance(dist, [Q(0)] * len(dist), selected)
    for anchor, radius, mass in placements:
        if not isinstance(anchor, int) or not 0 <= anchor < len(dist):
            raise ValueError("A placement anchor must be a leaf index")
        if not isinstance(radius, (int, Q)) or not isinstance(mass, (int, Q)):
            raise TypeError("Placement heights and masses must be integers or Fractions")
        if radius < 0 or mass < 0:
            raise ValueError("Placement heights and masses must be nonnegative")
    current = placement_objective(dist, placements, selected)
    epsilon, best_swap = Q(0), None
    for old in sorted(selected):
        for new in range(len(dist)):
            if new in selected:
                continue
            gain = current - placement_objective(dist, placements, (selected-{old})|{new})
            if gain > epsilon:
                epsilon, best_swap = gain, (old, new)
    return {"cost": current, "max_gain": epsilon,
            "gap_bound": len(selected) * epsilon, "best_swap": best_swap}


def placement_pam(dist, placements, selected):
    placements, selected, steps = tuple(placements), frozenset(selected), 0
    while True:
        cert = placement_certificate(dist, placements, selected)
        if cert["best_swap"] is None:
            return selected, cert, steps
        old, new = cert["best_swap"]
        selected = (selected-{old})|{new}
        steps += 1


def verify_placements():
    rng = random.Random(20261130)
    instances = selections = comparisons = 0
    for n in range(2, 8):
        for trial in range(2):
            tree = random_tree(list(range(n)), rng)
            dist = distance_matrix(tree)
            placements = [(rng.randrange(n), tree.height * Q(rng.randrange(9), 8),
                           Q(rng.randrange(6))) for _ in range(n+1)]
            instances += 1
            for anchor, radius, mass in placements:
                for other in range(n):
                    if dist[anchor][other] <= radius:
                        assert all(max(radius, dist[anchor][j]) == max(radius, dist[other][j])
                                   for j in range(n))
            def clip(t, radius):
                return Node(max(t.height-radius, Q(0)), t.leaves,
                            tuple(clip(c, radius) for c in t.children))
            for k in range(1, n+1):
                sets = [frozenset(x) for x in combinations(range(n), k)]
                costs = {x: placement_objective(dist, placements, x) for x in sets}
                for selected in sets:
                    selections += 1
                    represented = Q(0)
                    for anchor, radius, mass in placements:
                        masses = [Q(0)] * n
                        masses[anchor] = mass
                        clipped = clip(tree, radius)
                        represented += (clipped.height + radius/2) * mass - coverage(clipped, masses, selected)
                    assert represented == costs[selected]
                    cert = placement_certificate(dist, placements, selected)
                    for other in sets:
                        comparisons += 1
                        assert costs[selected] <= costs[other] + len(selected-other) * cert["max_gain"]
                    if cert["max_gain"] == 0:
                        assert costs[selected] == min(costs.values())
                _, final, _ = placement_pam(dist, placements, sets[0])
                assert final["cost"] == min(costs.values())
                assert final["gap_bound"] == 0
    print(json.dumps({"placement_instances": instances, "selections": selections,
                      "competitor_comparisons": comparisons,
                      "arithmetic": "exact Fraction", "status": "passed"}, indent=2))

if __name__ == "__main__":
    verify()
    verify_placements()
