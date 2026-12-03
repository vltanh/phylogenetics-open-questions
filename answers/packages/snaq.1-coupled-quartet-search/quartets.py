"""Exact quartet probabilities and pseudolikelihood for a metric candidate panel."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import prod

ZERO = Fraction(0)
ONE = Fraction(1)
UNIFORM = (Fraction(1, 3),) * 3


@dataclass(frozen=True)
class Parent:
    vertex: int
    survival: Fraction
    inheritance: Fraction = ONE

    def __post_init__(self):
        object.__setattr__(self, "survival", Fraction(self.survival))
        object.__setattr__(self, "inheritance", Fraction(self.inheritance))


class QuartetOracle:
    """Parents precede children. Vertex zero is the root.

    A parent edge carries z = exp(-t). There are at most two parents
    per vertex. Sites use either independent or common inheritance.
    """

    def __init__(self, parents: tuple[tuple[Parent, ...], ...], *, common=False):
        if not parents or parents[0]:
            raise ValueError("vertex zero must be the root")
        for child, edges in enumerate(parents[1:], start=1):
            if not 1 <= len(edges) <= 2 or sum(e.inheritance for e in edges) != 1:
                raise ValueError("each child must have one or two weighted parents")
            if any(not 0 <= e.vertex < child or not 0 <= e.survival <= 1
                   or not 0 <= e.inheritance <= 1 for e in edges):
                raise ValueError("invalid arc, vertex order or probability")
        self.parents = parents
        self.common = common
        self.cache = {(0, 0, 0, 0): UNIFORM}

    def _step(self, positions):
        """Give the split mass resolved at this state and the surviving states."""
        vertex = max(positions)
        at_vertex = [i for i, v in enumerate(positions) if v == vertex]
        parents = self.parents[vertex]
        choices = range(len(parents))
        if self.common:
            allocations = (((j,) * len(at_vertex), edge.inheritance)
                           for j, edge in enumerate(parents))
        else:
            allocations = ((a, prod(parents[j].inheritance for j in a))
                           for a in product(choices, repeat=len(at_vertex)))
        settled = [ZERO, ZERO, ZERO]
        later = {}
        for allocation, live in allocations:
            if not live:
                continue
            advanced = list(positions)
            for j, edge in enumerate(parents):
                labels = [i for i, a in zip(at_vertex, allocation, strict=True) if a == j]
                pairs = tuple(combinations(labels, 2))
                if pairs:
                    keep = edge.survival ** len(pairs)
                    hit = live * (1 - keep) / len(pairs)
                    for a, b in pairs:
                        # Complementary cherries specify the same unrooted split.
                        sister = b if a == 0 else 6 - a - b
                        settled[sister - 1] += hit
                    live *= keep
                for i in labels:
                    advanced[i] = edge.vertex
            if live:
                target = tuple(advanced)
                later[target] = later.get(target, ZERO) + live
        return settled, later

    def cf(self, positions):
        """Return 12|34, 13|24, 14|23 in this input order."""
        initial = tuple(positions)
        if len(initial) != 4 or any(not 0 <= v < len(self.parents) for v in initial):
            raise ValueError("provide four valid vertex positions")
        stack = [(initial, None)]
        while stack:
            state, step = stack.pop()
            if state in self.cache:
                continue
            if step is None:
                step = self._step(state)
                stack.append((state, step))
                stack.extend((target, None) for target in step[1] if target not in self.cache)
                continue
            settled, later = step
            for target, prob in later.items():
                for i, tail in enumerate(self.cache[target]):
                    settled[i] += prob * tail
            self.cache[state] = tuple(settled)
        return self.cache[initial]

    def table(self, samples):
        """All four-index subsets over sample slots, which may share species tips."""
        return {q: self.cf(tuple(samples[i] for i in q))
                for q in combinations(range(len(samples)), 4)}


def profile_grid(candidates, counts):
    """Score one shared metric point across every quartet row.

    candidates yields (topology_label, cf_table) for each metric point.
    Return all maximizing topologies and the exact common maximum.
    """
    best = None
    winners = set()
    for label, table in candidates:
        score = prod(table[q][i] ** m
                     for q, row in counts.items() for i, m in enumerate(row))
        if best is None or score > best:
            best, winners = score, {label}
        elif score == best:
            winners.add(label)
    return winners, best
