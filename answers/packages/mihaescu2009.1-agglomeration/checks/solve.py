"""Nonexpansive agglomeration under a certified distance-to-additivity criterion."""

import json
import sys
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, islice


def key(a, b):
    return min(a, b), max(a, b)


def q_scores(D, leaves):
    row = dict.fromkeys(leaves, F(0))
    for (u, v), d in D.items():
        row[u] += d
        row[v] += d
    return {p: (len(leaves) - 2) * d - row[p[0]] - row[p[1]] for p, d in D.items()}


def collapse(D, a, b, weight, shift=F(0)):
    """Retain a as a name for the merged block. A common shift is optional."""
    updated = {p: d for p, d in D.items() if a not in p and b not in p}
    for k in {v for p in D for v in p} - {a, b}:
        updated[key(a, k)] = weight * D[key(a, k)] + (1 - weight) * D[key(b, k)] + shift
    return updated


def quartet_gap(D, a, b, c, d):
    scores = sorted((D[key(a, b)] + D[key(c, d)], D[key(a, c)] + D[key(b, d)],
                     D[key(a, d)] + D[key(b, c)]))
    return (scores[-1] - scores[-2]) / 4


def lower_bound(D, leaves, budget):
    quartets = combinations(leaves, 4)
    candidates = quartets if budget is None else islice(quartets, budget)
    return max((quartet_gap(D, *q) for q in candidates), default=F(0))


def fit_upper(D, reference):
    return max((abs(d - reference[p]) for p, d in D.items()), default=F(0))


def tree_distances(edges, leaves):
    adjacency = defaultdict(dict)
    for a, b, w in edges:
        if a == b or w < 0 or b in adjacency[a]:
            raise ValueError("reference edges must define a nonnegative tree")
        adjacency[a][b] = adjacency[b][a] = F(w)
    if len(edges) != len(adjacency) - 1 or any(len(adjacency[v]) != 1 for v in leaves):
        raise ValueError("reference must be a tree with the supplied labelled leaves")
    distances = {}
    for a in leaves:
        queue, seen = [a], {a: F(0)}
        for u in queue:
            for v, w in adjacency[u].items():
                if v not in seen:
                    seen[v] = seen[u] + w
                    queue.append(v)
        if len(seen) != len(adjacency):
            raise ValueError("reference must be connected")
        distances.update(((a, b), seen[b]) for b in leaves if a < b)
    return distances


def build_reference(D, labels):
    """Build a feasible tree by conventional NJ and clip its final edge lengths."""
    active = {a: a for a in labels}
    edges = []
    while len(active) > 3:
        scores = q_scores(D, active)
        i, j = min(scores, key=lambda p: (scores[p], p))
        others = [v for v in active if v not in (i, j)]
        diff = sum(D[key(i, v)] - D[key(j, v)] for v in others)
        limb = (D[i, j] + diff / len(others)) / 2
        u = ("internal", len(edges))
        edges.extend(((active[i], u, max(0, limb)),
                      (active[j], u, max(0, D[i, j] - limb))))
        active[i] = u
        del active[j]
        D = collapse(D, i, j, F(1, 2), -D[i, j] / 2)
    a, b, c = sorted(active)
    node = ("internal", len(edges))
    for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
        limb = (D[key(i, j)] + D[key(i, k)] - D[key(j, k)]) / 2
        edges.append((active[i], node, max(0, limb)))
    return tree_distances(edges, labels)


def safe_interval(D, reference, leaves, a, b, bound):
    """Return all weights certified by this reference and lower bound."""
    outside = [k for k in leaves if k not in (a, b)]
    difference = {reference[key(a, k)] - reference[key(b, k)] for k in outside}
    if len(difference) != 1:
        return None
    if any(abs(D[i, j] - reference[i, j]) > bound for i, j in combinations(outside, 2)):
        return None
    low, high = F(0), F(1)
    for k in outside:
        first = D[key(a, k)] - reference[key(a, k)]
        last = D[key(b, k)] - reference[key(b, k)]
        slope = first - last
        if slope == 0:
            if abs(last) > bound:
                return None
            continue
        ends = sorted(((-bound - last) / slope, (bound - last) / slope))
        low, high = max(low, ends[0]), min(high, ends[1])
        if low > high:
            return None
    return low, high


def guarded_reduction(D, reference, leaves, a, b, target, budget):
    bound = lower_bound(D, leaves, budget)
    interval = safe_interval(D, reference, leaves, a, b, bound)
    if interval is None:
        chosen = F(int(target >= F(1, 2)))
    else:
        low, high = interval
        chosen = min(high, max(low, target))
    reduced = collapse(D, a, b, chosen)
    next_reference = collapse(reference, a, b, chosen)
    return reduced, next_reference, chosen, bound, interval


def run(labels, D, reference=None, target=F(1, 2), budget=256):
    """Decode the distances with an optional additive reference on the input labels."""
    labels = tuple(sorted(labels))
    if len(set(labels)) != len(labels) or len(labels) < 3 or set(D) != set(combinations(labels, 2)):
        raise ValueError("supply at least three labels and one distance per pair")
    if not 0 <= target <= 1 or (budget is not None and budget < 0):
        raise ValueError("supply a target weight in [0,1] and a nonnegative quartet budget")
    if reference is None:
        reference = build_reference(D, labels)
    active = {a: (a,) for a in labels}
    steps, splits = [], []
    while len(active) > 3:
        scores = q_scores(D, active)
        a, b = min(scores, key=lambda p: (scores[p], p))
        D, reference, weight, lower, interval = guarded_reduction(
            D, reference, tuple(sorted(active)), a, b, target, budget)
        block = tuple(sorted(active[a] + active.pop(b)))
        active[a] = block
        other = tuple(v for v in labels if v not in block)
        splits.append(min(block, other, key=lambda side: (len(side), side)))
        steps.append({"pair": [a, b], "weight": str(weight), "before_lower": str(lower),
                      "after_reference_upper": str(fit_upper(D, reference)),
                      "certifying_interval": list(map(str, interval)) if interval is not None else None})
    return {"splits": sorted(splits), "steps": steps}


if __name__ == "__main__":
    data = json.load(sys.stdin)
    labels = tuple(sorted(data["labels"]))
    distances = data["distances"]
    D = {key(a, b): F(value) for a, b, value in distances}
    if len(D) != len(distances):
        raise ValueError("supply one distance per pair")
    reference = None
    if "reference_edges" in data:
        reference = tree_distances([(u, v, F(w)) for u, v, w in data["reference_edges"]], labels)
    print(json.dumps(run(labels, D, reference, F(data.get("target_weight", "1/2")),
                         data.get("quartet_budget", 256)), indent=2))
