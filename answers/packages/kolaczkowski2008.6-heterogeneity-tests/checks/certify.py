"""Exact likelihood enclosures for tied heterogeneous F81 tree mixtures."""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from heapq import heappop, heappush
from itertools import count
from math import prod
from pathlib import Path
import json


def simplex_fill(bounds, rank):
    """An extreme feasible distribution, filling highest-priority entries first."""
    mass = [lower for lower, _ in bounds]
    spare = 1 - sum(mass)
    for j in rank:
        increase = min(spare, bounds[j][1] - mass[j])
        mass[j] += increase
        spare -= increase
    if spare != 0:
        raise ValueError("infeasible simplex bounds")
    return mass


def simplex_upper(bounds, values):
    rank = sorted(range(len(values)), key=values.__getitem__, reverse=True)
    mass = simplex_fill(bounds, rank)
    return sum(a * x for a, x in zip(mass, values, strict=True))


def feasible_simplex(bounds):
    return sum(lo for lo, _ in bounds) <= 1 <= sum(hi for _, hi in bounds)


def parse_model(case, leaves, state_count):
    box = {name: tuple(tuple(map(Fraction, pair)) for pair in bounds)
           for name, bounds in case["bounds"].items()}
    if any(not 0 <= lo <= hi <= 1 for bounds in box.values() for lo, hi in bounds):
        raise ValueError("all bounds must be intervals in [0,1]")
    scalar = set()
    simplex = set()

    def use(name, size, is_simplex):
        if name not in box or len(box[name]) != size:
            raise ValueError(f"block {name!r} must have size {size}")
        (simplex if is_simplex else scalar).add(name)

    def tree_of(node, visited):
        if isinstance(node, str):
            if node in visited or node not in leaves:
                raise ValueError(f"unknown or duplicate leaf {node!r}")
            visited.add(node)
            return leaves.index(node)
        if not isinstance(node, list) or not node:
            raise ValueError("an internal node needs at least one child")
        children = []
        for edge in node:
            retention, composition = edge["retention"], edge["composition"]
            use(retention, 1, False)
            use(composition, state_count, True)
            children.append((retention, composition, tree_of(edge["child"], visited)))
        return tuple(children)

    components = []
    for component in case["components"]:
        root = component["root"]
        use(root, state_count, True)
        visited = set()
        tree = tree_of(component["tree"], visited)
        if visited != set(leaves):
            raise ValueError("each component must contain all leaves")
        components.append((root, tree))
    weight = case["weights"]
    if not components:
        raise ValueError("empty mixture")
    use(weight, len(components), True)
    if scalar & simplex or scalar | simplex != set(box):
        raise ValueError("each block must be used, either as scalar or simplex")
    if any(not feasible_simplex(box[name]) for name in simplex):
        raise ValueError("infeasible simplex bounds")
    return (weight, tuple(components), simplex), box


def upper_pattern(model, box, pattern, state_count):
    """Local stochastic upper bounds, exact when all boxes are singleton."""
    weights, components, _ = model
    one = Fraction(1)

    def conditional(tree):
        if isinstance(tree, int):
            return [Fraction(int(s == pattern[tree])) for s in range(state_count)]
        likelihood = [one] * state_count
        for retention, composition, subtree in tree:
            child = conditional(subtree)
            reset = simplex_upper(box[composition], child)
            lo, hi = box[retention][0]
            for state in range(state_count):
                likelihood[state] *= max(
                    lo * child[state] + (one - lo) * reset,
                    hi * child[state] + (one - hi) * reset,
                )
        return likelihood

    component_mass = [simplex_upper(box[root], conditional(tree))
                      for root, tree in components]
    return simplex_upper(box[weights], component_mass)


def box_likelihood(model, box, counts, state_count):
    return prod((upper_pattern(model, box, pattern, state_count) ** multiplicity
                 for pattern, multiplicity in counts.items()), start=Fraction(1))


def feasible_point(model, box):
    _, _, simplex = model
    point = {}
    for name, bounds in box.items():
        mid = (bounds[0][0] + bounds[0][1]) / 2
        values = simplex_fill(bounds, range(len(bounds))) if name in simplex else [mid]
        point[name] = tuple((value, value) for value in values)
    return point


def bisect(model, box):
    _, _, simplex = model
    width, name, j = max((hi - lo, key, index)
                         for key, bounds in box.items()
                         for index, (lo, hi) in enumerate(bounds))
    if width == 0:
        return
    lo, hi = box[name][j]
    mid = (lo + hi) / 2
    for half in [(lo, mid), (mid, hi)]:
        new_bounds = list(box[name])
        new_bounds[j] = half
        if name not in simplex or feasible_simplex(new_bounds):
            yield box | {name: tuple(new_bounds)}


def enclosure(families, counts, state_count, max_splits, cutoff=None):
    """Enclose the maximum likelihood over a nonempty finite union of boxes."""
    front = []
    order = count()
    lower = Fraction(0)

    def add(model, box):
        nonlocal lower
        upper = box_likelihood(model, box, counts, state_count)
        candidate = box_likelihood(model, feasible_point(model, box), counts, state_count)
        lower = max(lower, candidate)
        if upper > lower:
            heappush(front, (-upper, next(order), model, box))

    for model, box in families:
        add(model, box)
    splits = 0
    while front and splits < max_splits:
        upper = max(-front[0][0], lower)
        if upper <= lower or (cutoff is not None and (upper < cutoff or lower >= cutoff)):
            break
        _, _, model, box = heappop(front)
        for child in bisect(model, box):
            add(model, child)
        splits += 1
    upper = max(-front[0][0], lower) if front else lower
    return lower, upper, splits


def predictive_mass(samples, n_patterns):
    """Laplace predictive likelihood of one ordered sequence of patterns."""
    seen = Counter()
    mass = Fraction(1)
    for i, pattern in enumerate(samples):
        mass *= Fraction(seen[pattern] + 1, i + n_patterns)
        seen[pattern] += 1
    return mass, seen


def run(data):
    leaves = data["leaves"]
    if len(leaves) < 2 or len(set(leaves)) != len(leaves):
        raise ValueError("at least two distinct leaf names are required")
    states = data["states"]
    if type(states) is not int or states < 2:
        raise ValueError("states must be an integer at least two")
    samples = [tuple(pattern) for pattern in data["patterns"]]
    if any(len(pattern) != len(leaves) or
           any(type(x) is not int or not 0 <= x < states for x in pattern)
           for pattern in samples):
        raise ValueError("patterns must give one valid integer state per leaf")
    alpha = Fraction(data.get("alpha", "1/20"))
    if not 0 < alpha < 1:
        raise ValueError("alpha must be in (0, 1)")
    max_splits = data.get("max_splits", 100)
    if type(max_splits) is not int or max_splits < 0:
        raise ValueError("max_splits must be a nonnegative integer")
    numerator, counts = predictive_mass(samples, states ** len(leaves))
    cutoff = alpha * numerator
    answer = {}
    for test, cases in data["nulls"].items():
        if not cases:
            raise ValueError("each null needs at least one model box")
        family = [parse_model(case, leaves, states) for case in cases]
        lower, upper, splits = enclosure(family, counts, states, max_splits, cutoff)
        answer[test] = {
            "lower_null_likelihood": str(lower),
            "upper_null_likelihood": str(upper),
            "evidence_lower_bound": str(numerator / upper) if upper else "infinity",
            "reject": upper < cutoff,
            "splits": splits,
        }
    return {"observations": len(samples), "predictive_mass": str(numerator), "nulls": answer}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(json.loads(args.data.read_text())), indent=2))
