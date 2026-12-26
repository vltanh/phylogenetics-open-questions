#!/usr/bin/env python3
"""Minimum-good-support quartet decoder with exact rational weights.

Returns a candidate and its observed disagreement weight. Recovery of a hidden
tree is conditional on the signal/pollution assumptions in the paper; the
disagreement report alone is not a certificate of recovery.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
import json
from typing import Iterable

from decoder import Component, Decoded, Quartet, TreeQueries, cross_pairs


class IndexedMinHeap:
    """One heap entry per active unordered pair; no stale-entry accumulation."""

    def __init__(self, n: int, values: list[Fraction], reverse_ties: bool):
        self.values = values
        self.reverse_ties = reverse_ties
        self.items = [a * n + b for a in range(n) for b in range(a + 1, n)]
        self.position = [-1] * (n * n)
        for i, pair in enumerate(self.items):
            self.position[pair] = i
        for i in range(len(self.items) // 2 - 1, -1, -1):
            self._down(i)

    def _less(self, left: int, right: int) -> bool:
        a, b = self.items[left], self.items[right]
        if self.values[a] != self.values[b]:
            return self.values[a] < self.values[b]
        return a > b if self.reverse_ties else a < b

    def _swap(self, a: int, b: int) -> None:
        self.items[a], self.items[b] = self.items[b], self.items[a]
        self.position[self.items[a]] = a
        self.position[self.items[b]] = b

    def _up(self, i: int) -> None:
        while i and self._less(i, (i - 1) // 2):
            parent = (i - 1) // 2
            self._swap(i, parent)
            i = parent

    def _down(self, i: int) -> None:
        while 2 * i + 1 < len(self.items):
            child = 2 * i + 1
            if child + 1 < len(self.items) and self._less(child + 1, child):
                child += 1
            if not self._less(child, i):
                return
            self._swap(i, child)
            i = child

    def adjust(self, pair: int, delta: Fraction) -> None:
        self.values[pair] += delta
        assert self.values[pair] >= 0
        i = self.position[pair]
        if i >= 0:
            if delta < 0:
                self._up(i)
            elif delta > 0:
                self._down(i)

    def remove(self, pair: int) -> None:
        i = self.position[pair]
        if i < 0:
            return
        last = self.items.pop()
        self.position[pair] = -1
        if i < len(self.items):
            self.items[i] = last
            self.position[last] = i
            if i and self._less(i, (i - 1) // 2):
                self._up(i)
            else:
                self._down(i)

    def minimum(self) -> int:
        return self.items[0]


@dataclass
class RobustDecoded:
    components: tuple[Component, ...]
    merges: list[tuple[int, int]]
    record_moves: int
    discarded: int
    total_weight: Fraction
    disagreement_weight: Fraction
    selected_good_support: list[Fraction]

    def newick(self) -> str:
        return Decoded.newick(self)


def exact_weight(value) -> Fraction:
    """Integers, Fraction values, and rational strings; never binary floats."""
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise ValueError('weights must be nonnegative integers or rational strings, e.g. "1/10"')
    try:
        weight = Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError('invalid rational weight') from exc
    if weight < 0:
        raise ValueError('weights must be nonnegative')
    return weight


def decode_weighted(n: int, quartets: Iterable[Quartet],
                    weights: Iterable[int | str | Fraction] | None = None, *,
                    reverse_ties: bool = False) -> RobustDecoded:
    """Return the minimum-good candidate, retaining an honest disagreement report.

    With unit-cost rational arithmetic and expected constant-time set operations,
    the bound is O((n^2 + m log n) log n) operations and O(n^2 + m) storage.
    Numerator/denominator bit costs are additional. Direct-address incidence
    lists give the corresponding deterministic unit-arithmetic bound.
    """
    if isinstance(n, bool) or not isinstance(n, int) or n < 3:
        raise ValueError('at least three taxa are required')
    original = [tuple(q) for q in quartets]
    for q in original:
        if (len(q) != 4 or len(set(q)) != 4
                or any(isinstance(x, bool) or not isinstance(x, int) or not 0 <= x < n for x in q)):
            raise ValueError('each quartet needs four distinct integer labels in 0..n-1')
    mass = [Fraction(1)] * len(original) if weights is None else [exact_weight(w) for w in weights]
    if len(mass) != len(original):
        raise ValueError('weights and quartets must have the same length')
    records = original.copy()
    incidence = [set() for _ in range(n)]
    good = [Fraction(0)] * (n * n)
    active = [True] * n
    sizes = [1] * n
    components: list[Component] = list(range(n))

    def pair_id(a, b):
        return min(a, b) * n + max(a, b)

    for i, q in enumerate(records):
        for x in q:
            incidence[x].add(i)
        for a, b in cross_pairs(q):
            good[pair_id(a, b)] += mass[i]
    heap = IndexedMinHeap(n, good, reverse_ties)

    def adjust(q, delta):
        for a, b in cross_pairs(q):
            heap.adjust(pair_id(a, b), delta)

    remaining = n
    moves = discarded = 0
    merges = []
    selected_support = []
    while remaining > 3:
        pair = heap.minimum()
        a, b = divmod(pair, n)
        assert active[a] and active[b]
        selected_support.append(good[pair])
        keep, drop = (a, b) if sizes[a] >= sizes[b] else (b, a)
        components[keep] = (components[keep], components[drop])
        sizes[keep] += sizes[drop]
        merges.append((keep, drop))
        for x in range(n):
            if active[x] and x != drop:
                heap.remove(pair_id(drop, x))
        active[drop] = False
        for i in tuple(incidence[drop]):
            q = records[i]
            assert q is not None
            adjust(q, -mass[i])
            for x in q:
                incidence[x].remove(i)
            image = tuple(keep if x == drop else x for x in q)
            moves += 1
            if len(set(image)) < 4:
                records[i] = None
                discarded += 1
            else:
                records[i] = image
                for x in image:
                    incidence[x].add(i)
                adjust(image, mass[i])
        remaining -= 1
        assert len(heap.items) == remaining * (remaining - 1) // 2
    answer = tuple(components[i] for i in range(n) if active[i])
    query = TreeQueries(answer, n)
    disagreement = sum((w for q, w in zip(original, mass) if not query.displays(q)), Fraction(0))
    return RobustDecoded(answer, merges, moves, discarded, sum(mass, Fraction(0)),
                         disagreement, selected_support)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON with n, quartets, and optional exact rational weights')
    parser.add_argument('--reverse-ties', action='store_true')
    args = parser.parse_args()
    with open(args.input) as source:
        data = json.load(source)
    result = decode_weighted(data['n'], data['quartets'], data.get('weights'),
                             reverse_ties=args.reverse_ties)
    print(json.dumps({'tree': result.newick(),
                      'total_weight': str(result.total_weight),
                      'disagreement_weight': str(result.disagreement_weight),
                      'all_positive_weight_records_displayed': result.disagreement_weight == 0,
                      'recovery_guarantee': 'conditional on the paper\'s signal/pollution assumptions',
                      'selected_good_support': [str(w) for w in result.selected_good_support],
                      'record_moves': result.record_moves, 'discarded': result.discarded,
                      'merges': result.merges}, indent=2))


if __name__ == '__main__':
    main()
