"""Exact fixed-composition null counts for a topologically ordered POA graph."""

from collections import Counter
from dataclasses import dataclass
from functools import cache
from math import factorial, prod


@dataclass(frozen=True)
class Model:
    pred: tuple
    scores: tuple
    opening_i: int
    extension_i: int
    opening_d: int
    extension_d: int

    def empty_row(self):
        zeros = (0,) * len(self.pred)
        return zeros, zeros

    def deletion_row(self, matches, insertions):
        deletions = []
        for previous_nodes in self.pred:
            deletion = max(
                (
                    max(
                        matches[u] - self.opening_d,
                        insertions[u] - self.opening_d,
                        deletions[u] - self.extension_d,
                    )
                    for u in previous_nodes
                ),
                default=0,
            )
            deletions.append(max(0, deletion))
        return tuple(deletions)

    def advance(self, row, symbol):
        matches, insertions = row
        deletions = self.deletion_row(matches, insertions)
        new_matches = []
        new_insertions = []
        for v, previous_nodes in enumerate(self.pred):
            predecessor = max(
                (max(matches[u], insertions[u], deletions[u]) for u in previous_nodes),
                default=0,
            )
            new_matches.append(max(0, self.scores[v][symbol] + predecessor))
            new_insertions.append(
                max(
                    0,
                    matches[v] - self.opening_i,
                    deletions[v] - self.opening_i,
                    insertions[v] - self.extension_i,
                )
            )
        new_row = tuple(new_matches), tuple(new_insertions)
        return new_row, max(
            (0, *new_matches, *new_insertions, *self.deletion_row(*new_row))
        )

    def local_score(self, word):
        row = self.empty_row()
        best = 0
        for symbol in word:
            row, row_maximum = self.advance(row, symbol)
            best = max(best, row_maximum)
        return best

    def suffix_ceiling(self, row, counts):
        letter_cap = sum(
            n * max(0, max((score[a] for score in self.scores), default=0))
            for a, n in enumerate(counts)
        )
        node_cap = [
            max(0, max((score[a] for a, n in enumerate(counts) if n), default=0))
            for score in self.scores
        ]
        later_gain = [0] * len(self.pred)
        for v in reversed(range(len(self.pred))):
            for u in self.pred[v]:
                later_gain[u] = max(later_gain[u], node_cap[v] + later_gain[v])
        fresh_gain = min(
            letter_cap,
            max((cap + later for cap, later in zip(node_cap, later_gain)), default=0),
        )
        matches, insertions = row
        deletions = self.deletion_row(matches, insertions)
        continued_gain = max(
            (
                max(matches[v], insertions[v], deletions[v])
                + min(letter_cap, later_gain[v])
                for v in range(len(self.pred))
            ),
            default=0,
        )
        return max(fresh_gain, continued_gain)


@cache
def completions(counts):
    return factorial(sum(counts)) // prod(factorial(n) for n in counts)


def tail_interval(model, counts, threshold, *, max_layers=None, prune=True):
    """Return inclusive lower and upper counts, by first-hit prefix partitions."""
    if threshold <= 0:
        return (completions(counts),) * 2

    frontier = Counter({(counts, model.empty_row()): 1})
    lower = 0
    layers = sum(counts) if max_layers is None else min(sum(counts), max_layers)
    for _ in range(layers):
        next_frontier = Counter()
        for (remaining, row), multiplicity in frontier.items():
            if prune and model.suffix_ceiling(row, remaining) < threshold:
                continue
            for symbol, count in enumerate(remaining):
                if count == 0:
                    continue
                rest = (
                    remaining[:symbol] + (count - 1,) + remaining[symbol + 1 :]
                )
                next_row, row_maximum = model.advance(row, symbol)
                if row_maximum >= threshold:
                    lower += multiplicity * completions(rest)
                elif any(rest):
                    next_frontier[(rest, next_row)] += multiplicity
        frontier = next_frontier

    unresolved = sum(
        multiplicity * completions(remaining)
        for (remaining, _), multiplicity in frontier.items()
        if any(remaining)
    )
    return lower, lower + unresolved
