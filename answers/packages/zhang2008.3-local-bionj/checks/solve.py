"""Exact and sampled basin frequencies for the local BioNJ construction."""

import json
import sys
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import combinations
from random import Random


def key(a, b):
    return min(a, b), max(a, b)


def split(side, leaves):
    other = tuple(a for a in leaves if a not in side)
    return min(tuple(sorted(side)), other, key=lambda group: (len(group), group))


@dataclass(frozen=True)
class State:
    labels: tuple
    blocks: tuple
    distances: tuple
    variances: tuple

    def matrices(self):
        keys = list(combinations(self.labels, 2))
        return dict(zip(keys, self.distances)), dict(zip(keys, self.variances))


class QuartetGuard:
    """Incrementally count the quartets opposing each candidate pair."""

    def __init__(self, original, labels, margin):
        self.original = original
        self.margin = margin
        counts = dict.fromkeys(combinations(labels, 2), 0)
        for quartet in combinations(labels, 4):
            for a, b in combinations(quartet, 2):
                c, d = tuple(x for x in quartet if x not in (a, b))
                counts[a, b] += self.violation(a, b, c, d)
        self.counts = {labels: counts}

    def violation(self, a, b, c, d):
        D = self.original
        pair = D[key(a, b)] + D[key(c, d)]
        other = min(D[key(a, c)] + D[key(b, d)], D[key(a, d)] + D[key(b, c)])
        return other - pair <= self.margin

    def remove(self, labels, deleted, remember):
        remaining = tuple(a for a in labels if a != deleted)
        if remaining not in self.counts:
            before = self.counts[labels]
            counts = {edge: before[edge] for edge in combinations(remaining, 2)}
            for triple in combinations(remaining, 3):
                for a, b in combinations(triple, 2):
                    c, = (x for x in triple if x not in (a, b))
                    counts[a, b] -= self.violation(a, b, c, deleted)
            self.counts[remaining] = counts
        if not remember:
            del self.counts[labels]


def basin_counts(vertices, scores):
    """Uniform starting vertices flow along reciprocal row-minimum chains."""
    next_vertex = {}
    for a, b in scores:
        if a not in next_vertex or (scores[a, b], (a, b)) < (
                scores[key(a, next_vertex[a])], key(a, next_vertex[a])):
            next_vertex[a] = b
        if b not in next_vertex or (scores[a, b], (a, b)) < (
                scores[key(b, next_vertex[b])], key(b, next_vertex[b])):
            next_vertex[b] = a
    sinks = {}
    for a in vertices:
        if a not in next_vertex:
            continue
        path = []
        while a not in sinks:
            b = next_vertex[a]
            if next_vertex[b] == a:
                sinks[a] = sinks[b] = key(a, b)
                break
            path.append(a)
            a = b
        for vertex in path:
            sinks[vertex] = sinks[a]
    return Counter(sinks.values())


def options(state, guard):
    D, _ = state.matrices()
    m = len(state.labels)
    row = dict.fromkeys(state.labels, Fraction(0))
    for (a, b), d in D.items():
        row[a] += d
        row[b] += d
    allowed = D.keys()
    retained = False
    if guard is not None:
        compliant = [p for p, failures in guard.counts[state.labels].items() if failures == 0]
        if compliant:
            allowed = compliant
            retained = True
    scores = {(a, b): (m - 2) * D[a, b] - row[a] - row[b] for a, b in allowed}
    return basin_counts(state.labels, scores), retained


def reduce(state, a, b, method):
    D, V = state.matrices()
    ia, ib = (state.labels.index(v) for v in (a, b))
    outside = [k for k in state.labels if k not in (a, b)]
    m = len(state.labels)
    diff = sum(D[key(a, k)] - D[key(b, k)] for k in outside)
    limb_a = (D[a, b] + diff / (m - 2)) / 2
    limb_b = D[a, b] - limb_a
    weight = Fraction(1, 2)
    if method == "bionj":
        numerator = sum(V[key(b, k)] - V[key(a, k)] for k in outside)
        denominator = 2 * (m - 2) * V[a, b]
        if denominator > 0:
            weight = min(Fraction(1), max(Fraction(0), weight + numerator / denominator))
        elif denominator < 0 or numerator:
            weight = Fraction(int(numerator > 0))
    for k in outside:
        x, y = key(a, k), key(b, k)
        D[x] = weight * (D[x] - limb_a) + (1 - weight) * (D[y] - limb_b)
        V[x] = weight * V[x] + (1 - weight) * V[y] - weight * (1 - weight) * V[a, b]
    labels = tuple(k for k in state.labels if k != b)
    blocks = list(state.blocks)
    blocks[ia] = tuple(sorted(blocks[ia] + blocks[ib]))
    blocks.pop(ib)
    pairs = tuple(combinations(labels, 2))
    return State(labels, tuple(blocks), tuple(D[p] for p in pairs), tuple(V[p] for p in pairs))


def initial_state(labels, distances, variances=None):
    labels = tuple(sorted(labels))
    pairs = tuple(combinations(labels, 2))
    if len(labels) < 3 or len(set(labels)) != len(labels) or set(pairs) != set(distances):
        raise ValueError("provide at least three distinct labels and all unordered distances")
    if variances is not None and set(variances) != set(pairs):
        raise ValueError("provide every unordered variance or omit the variance table")
    vector = tuple(Fraction(distances[p]) for p in pairs)
    return State(labels, tuple((a,) for a in labels), vector,
                 vector if variances is None else tuple(Fraction(variances[p]) for p in pairs))


def exact_outcomes(initial, method="bionj", margin=None):
    leaves = initial.labels
    guard = None if margin is None else QuartetGuard(initial.matrices()[0], leaves, margin)

    @cache
    def visit(state):
        if len(state.labels) == 3:
            return {(frozenset(), True): Fraction(1)}
        pairs, retained = options(state, guard)
        total = sum(pairs.values())
        outcomes = Counter()
        for (a, b), count in pairs.items():
            child = reduce(state, a, b, method)
            if guard is not None:
                guard.remove(state.labels, b, remember=True)
            added = split(child.blocks[child.labels.index(a)], leaves)
            for (splits, certified), prob in visit(child).items():
                outcomes[splits | {added}, retained and certified] += Fraction(count, total) * prob
        return outcomes

    return visit(initial)


def sample_outcome(initial, rng, method="bionj", margin=None):
    leaves = initial.labels
    guard = None if margin is None else QuartetGuard(initial.matrices()[0], leaves, margin)
    state, splits, certified = initial, set(), True
    while len(state.labels) > 3:
        pairs, retained = options(state, guard)
        certified = certified and retained
        draw = rng.randrange(sum(pairs.values()))
        for (a, b), count in pairs.items():
            if draw < count:
                break
            draw -= count
        if guard is not None:
            guard.remove(state.labels, b, remember=False)
        state = reduce(state, a, b, method)
        splits.add(split(state.blocks[state.labels.index(a)], leaves))
    return frozenset(splits), certified


if __name__ == "__main__":
    data = json.load(sys.stdin)
    distances = {key(a, b): Fraction(value) for a, b, value in data["distances"]}
    variances = {key(a, b): Fraction(value) for a, b, value in data.get("variances", [])}
    initial = initial_state(data["labels"], distances, variances or None)
    method = data.get("method", "bionj")
    if method not in ("bionj", "nj"):
        raise ValueError("method must be bionj or nj")
    margin = Fraction(data["quartet_margin"]) if "quartet_margin" in data else None
    if margin is not None and margin < 0:
        raise ValueError("quartet margin must be nonnegative")
    runs = data.get("runs", 0)
    if runs < 0:
        raise ValueError("runs must be nonnegative")
    if runs:
        rng = Random(data.get("seed", 0))
        counts = Counter(sample_outcome(initial, rng, method, margin) for _ in range(runs))
        outcomes = {event: Fraction(count, runs) for event, count in counts.items()}
    else:
        outcomes = exact_outcomes(initial, method, margin)
    keyed = sorted((tuple(sorted(splits)), all_guarded, prob)
                   for (splits, all_guarded), prob in outcomes.items())
    print(json.dumps([{"splits": groups, "all_guarded": guarded, "frequency": str(prob)}
                      for groups, guarded, prob in keyed], indent=2))
