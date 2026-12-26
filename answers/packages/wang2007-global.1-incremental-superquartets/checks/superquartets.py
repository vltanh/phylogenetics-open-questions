#!/usr/bin/env python3
"""Exact reference super-quartet aggregation; the score oracle is supplied by callers.

The oracle receives four immutable rooted components in active-ID order and returns
three normalized weights, for splits 01|23, 02|13, 03|12. It must return the same
answer for the same arguments throughout a run. Fractions avoid numerical drift.
This file does not claim to implement a continuous maximum-likelihood optimizer.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import comb
from typing import Callable

Pair = tuple[int, int]
Quartet = tuple[int, int, int, int]
Weights = tuple[Fraction, Fraction, Fraction]
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


@dataclass(frozen=True)
class Component:
    """A leaf or an immutable rooted binary component; children share structure."""
    label: int | None = None
    children: tuple["Component", "Component"] | None = None


@dataclass
class Result:
    trace: list
    calls: int
    births: int
    deaths: int
    scatter_updates: int
    peak_cached_quartets: int
    peak_matrix_entries: int
    tree: tuple[Component, Component, Component]


def destroy_quartets(active: tuple[int, ...], a: int, b: int):
    """All old quartets meeting {a,b}, once each; O(m^3) enumeration."""
    rest = tuple(x for x in active if x != a and x != b)
    for triple in combinations(rest, 3):
        yield tuple(sorted((a,) + triple))
        yield tuple(sorted((b,) + triple))
    for pair in combinations(rest, 2):
        yield tuple(sorted((a, b) + pair))


def scatter(matrix: dict[Pair, Fraction], q: Quartet, weights: Weights, sign=1):
    for split, weight in zip(SPLITS, weights):
        for i, j in split:
            p = tuple(sorted((q[i], q[j])))
            matrix[p] = matrix.get(p, Fraction(0)) + sign * weight


def run(n: int, scorer: Callable[[tuple[Component, ...]], Weights], mode="cached", record_trace=False) -> Result:
    """Run the full, cached, or quadratic-memory version with the same tie rule.

    Set record_trace=True for diagnostic exact trace comparisons. The default
    stores no trace, so the quadratic mode uses O(n^2) aggregate working memory.
    """
    if n < 4 or mode not in {"full", "cached", "quadratic"}:
        raise ValueError("need n >= 4 and mode full/cached/quadratic")
    active = tuple(range(n))
    components = {i: Component(label=i) for i in active}
    next_id = n
    cache = {}
    matrix = {}
    trace = []
    calls = births = deaths = touches = peak_cache = peak_matrix = 0

    def score(q):
        nonlocal calls
        calls += 1
        weights = tuple(Fraction(w) for w in scorer(tuple(components[i] for i in q)))
        if len(weights) != 3 or min(weights) < 0 or sum(weights) != 1:
            raise ValueError("the oracle must return three nonnegative weights summing to one")
        return weights

    def add(q):
        nonlocal births, touches, peak_cache
        weights = score(q)
        births += 1
        scatter(matrix, q, weights)
        touches += 6
        if mode == "cached":
            cache[q] = weights
            peak_cache = max(peak_cache, len(cache))

    if mode != "full":
        for q in combinations(active, 4):
            add(q)

    while len(active) >= 4:
        if mode == "full":
            matrix = {}
            for q in combinations(active, 4):
                scatter(matrix, q, score(q))
                touches += 6
        assert set(matrix) == set(combinations(active, 2))
        peak_matrix = max(peak_matrix, len(matrix))
        # Equivalent to maximizing confidence: the positive denominator is shared.
        a, b = min(matrix, key=lambda pair: (-matrix[pair], pair))
        denominator = comb(len(active) - 2, 2)
        confidence = {pair: value / denominator for pair, value in matrix.items()}
        if record_trace:
            trace.append((active, tuple(sorted(matrix.items())), (a, b), tuple(sorted(confidence.items()))))
        c = next_id
        next_id += 1
        components[c] = Component(children=(components[a], components[b]))
        rest = tuple(x for x in active if x != a and x != b)
        if len(active) == 4:
            active = rest + (c,)
            break

        if mode != "full":
            for q in destroy_quartets(active, a, b):
                weights = cache.pop(q) if mode == "cached" else score(q)
                deaths += 1
                scatter(matrix, q, weights, -1)
                touches += 6
            # Destroyed components never occur in a later quartet.
            for pair in list(matrix):
                if a in pair or b in pair:
                    del matrix[pair]
            for triple in combinations(rest, 3):
                add(tuple(sorted(triple + (c,))))
        active = rest + (c,)

    return Result(trace, calls, births, deaths, touches, peak_cache, peak_matrix,
                  tuple(components[i] for i in active))


def counts(n: int):
    if n < 4:
        raise ValueError("need n >= 4")
    born = comb(n, 4) + comb(n - 1, 4)
    return {"full": comb(n + 1, 5), "cached": born,
            "quadratic": 2 * born - 1, "births": born, "deaths": born - 1}
