#!/usr/bin/env python3
"""Exact top-k selection for nonnegative weighted finite automata.

This is an executable prototype for the paper's scoring model. It is not a
replacement for HMMER's null2/domain-score pipeline. All arithmetic is rational.
Envelope construction is query independent and can be reused for many queries.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import count
from typing import Iterable

DNA = "ACGT"


@dataclass(frozen=True)
class Automaton:
    """A finite nonnegative word-weight function, without silent transitions.

    The start vector includes the model's prior/size multiplier. Each transition
    is (source, destination, symbol, coefficient). An ordinary finite HMM can
    put its transition-times-emission probabilities in these coefficients.
    A profile chain is a special case. Nonnegative envelope automata need not
    themselves be stochastic.
    """

    name: str
    start: tuple[F, ...]
    finish: tuple[F, ...]
    transitions: tuple[tuple[int, int, str, F], ...]

    def __post_init__(self) -> None:
        n = len(self.start)
        if n == 0 or len(self.finish) != n:
            raise ValueError("start and finish must have the same positive length")
        if any(type(x) not in (int, F) or x < 0 for x in self.start + self.finish):
            raise ValueError("expected nonnegative rational coefficients")
        seen = set()
        for u, v, a, weight in self.transitions:
            if (type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n)
                    or type(weight) not in (int, F) or weight < 0 or not isinstance(a, str) or len(a) != 1):
                raise ValueError("invalid transition")
            if (u, v, a) in seen:
                raise ValueError("combine parallel transitions before construction")
            seen.add((u, v, a))

    def score(self, word: str) -> F:
        """Forward sum over all state paths emitting exactly word."""
        by_symbol: dict[str, list[tuple[int, int, F]]] = {}
        for u, v, a, weight in self.transitions:
            by_symbol.setdefault(a, []).append((u, v, weight))
        current = list(self.start)
        for symbol in word:
            nxt = [F(0)] * len(current)
            for u, v, weight in by_symbol.get(symbol, ()):
                if current[u]:
                    nxt[v] += current[u] * weight
            current = nxt
        return sum((x * y for x, y in zip(current, self.finish)), F(0))


def envelope(a: Automaton, b: Automaton) -> Automaton:
    """Coefficientwise maximum, with missing transitions assigned zero."""
    size = max(len(a.start), len(b.start))

    def pad(xs):
        return xs + (F(0),) * (size - len(xs))

    edges: dict[tuple[int, int, str], F] = {}
    for model in (a, b):
        for u, v, symbol, weight in model.transitions:
            key = (u, v, symbol)
            edges[key] = max(edges.get(key, F(0)), weight)
    return Automaton(
        "envelope",
        tuple(max(x, y) for x, y in zip(pad(a.start), pad(b.start))),
        tuple(max(x, y) for x, y in zip(pad(a.finish), pad(b.finish))),
        tuple((*key, value) for key, value in sorted(edges.items())),
    )


@dataclass(frozen=True)
class Node:
    bound: Automaton
    minimum_id: int
    model_id: int | None = None
    left: Node | None = None
    right: Node | None = None


def build_index(models: list[Automaton], ids: Iterable[int] | None = None) -> Node:
    """Balanced parameter-envelope index. Leaf order is an explicit input.

    Grouping similar profiles makes bounds tighter. The correctness theorem
    places no restriction on the grouping. Every supplied HMM is a candidate,
    including models trained at internal nodes of an original UPP hierarchy.
    """
    labels = list(range(len(models))) if ids is None else list(ids)
    if not labels or len(labels) != len(set(labels)):
        raise ValueError("provide at least one distinct valid model identifier")
    if any(type(i) is not int or i < 0 or i >= len(models) for i in labels):
        raise ValueError("invalid model identifier")

    def go(lo: int, hi: int) -> Node:
        if hi == lo + 1:
            i = labels[lo]
            return Node(models[i], i, i)
        split = (lo + hi) // 2
        left, right = go(lo, split), go(split, hi)
        return Node(
            envelope(left.bound, right.bound),
            min(left.minimum_id, right.minimum_id),
            left=left,
            right=right,
        )

    return go(0, len(labels))


@dataclass
class Selection:
    ranked: list[tuple[int, F]]
    envelope_evaluations: int
    exact_leaf_evaluations: int
    expanded_nodes: int
    frontier_upper: F | None


def top_k(index: Node, word: str, k: int) -> Selection:
    """Return exact largest scores, breaking ties by ascending model ID.

    An exact leaf can be emitted when it is first in the optimistic frontier.
    Every unseen leaf has score no larger than its ancestor envelope, and its
    ID is no smaller than that ancestor's minimum ID. Thus no post-normalizing
    over the whole ensemble is needed to select the top k.
    """
    if type(k) is not int or k < 1:
        raise ValueError("k must be positive")
    serial = count()
    queue: list[tuple[F, int, int, Node]] = []
    evaluations = leaf_evaluations = expanded = 0

    def push(node: Node) -> None:
        nonlocal evaluations, leaf_evaluations
        value = node.bound.score(word)
        evaluations += 1
        leaf_evaluations += node.model_id is not None
        heappush(queue, (-value, node.minimum_id, next(serial), node))

    push(index)
    ranked: list[tuple[int, F]] = []
    while queue and len(ranked) < k:
        neg_value, _, _, node = heappop(queue)
        if node.model_id is not None:
            ranked.append((node.model_id, -neg_value))
        else:
            assert node.left is not None and node.right is not None
            expanded += 1
            push(node.left)
            push(node.right)
    if len(ranked) != k:
        raise ValueError("k exceeds the number of indexed candidates")
    return Selection(
        ranked, evaluations, leaf_evaluations, expanded,
        -queue[0][0] if queue else None,
    )


def exhaustive_top_k(models: list[Automaton], word: str, k: int) -> list[tuple[int, F]]:
    values = [(i, m.score(word)) for i, m in enumerate(models)]
    return sorted(values, key=lambda pair: (-pair[1], pair[0]))[:k]


def profile_from_rows(name: str, rows: list[str], alphabet: str = DNA) -> Automaton:
    """Ungapped profile with one pseudocount per alphabet symbol per site."""
    if not rows or len({len(row) for row in rows}) != 1:
        raise ValueError("a nonempty rectangular alignment is required")
    if not alphabet or len(set(alphabet)) != len(alphabet):
        raise ValueError("alphabet must be nonempty with distinct symbols")
    length, n = len(rows[0]), len(rows)
    if any(set(row) - set(alphabet) for row in rows):
        raise ValueError("unexpected symbol")
    transitions = []
    for j in range(length):
        for a in alphabet:
            p = F(sum(row[j] == a for row in rows) + 1, n + len(alphabet))
            transitions.append((j, j + 1, a, p))
    return Automaton(
        name, (F(n),) + (F(0),) * length,
        (F(0),) * length + (F(1),), tuple(transitions),
    )


def family_rows(t: int, multiplicity: int = 1) -> tuple[list[str], ...]:
    """Four actual row sets used by the strict greedy-failure family."""
    if t < 0 or multiplicity < 1:
        raise ValueError("invalid family parameter")
    a1 = (["AA" * t] * 5 + ["AC" * t] * 10 + ["CC" * t] * 5) * multiplicity
    a2 = (["AA" * t] * 9 + ["CA" * t] * 10 + ["CC" * t]) * multiplicity
    b1 = (["AA" * t] * 9 + ["CC" * t] * 11) * multiplicity
    return a1, a2, b1, list(b1)


def seven_models(t: int) -> list[Automaton]:
    a1, a2, b1, b2 = family_rows(t)
    a, b = a1 + a2, b1 + b2
    rowsets = [a + b, a, b, a1, a2, b1, b2]
    names = ["root", "A", "B", "A1", "A2", "B1", "B2"]
    return [profile_from_rows(name, rows) for name, rows in zip(names, rowsets)]


def greedy_seven(models: list[Automaton], word: str, early_stop: bool) -> tuple[int, list[int]]:
    """UPP2's stated decision rules on the seven-node hierarchy."""
    children = {0: (1, 2), 1: (3, 4), 2: (5, 6)}
    values = {0: models[0].score(word)}
    current = 0
    while current in children:
        pair = children[current]
        for i in pair:
            values[i] = models[i].score(word)
        incumbent = min(values, key=lambda i: (-values[i], i))
        if early_stop and all(values[i] < values[incumbent] for i in pair):
            break
        current = min(pair, key=lambda i: (-values[i], i))
    winner = min(values, key=lambda i: (-values[i], i))
    return winner, list(values)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--motifs", type=int, default=6)
    parser.add_argument("--top", type=int, default=1)
    args = parser.parse_args()
    models = seven_models(args.motifs)
    word = "AC" * args.motifs
    answer = top_k(build_index(models), word, args.top)
    print("Exact selection:", [(models[i].name, str(s)) for i, s in answer.ranked])
    for stop in (False, True):
        chosen, visited = greedy_seven(models, word, stop)
        print("EarlyStop" if stop else "Hierarchical", models[chosen].name,
              "visited", [models[i].name for i in visited])
    print("Forward evaluations:", answer.envelope_evaluations,
          "including exact leaves:", answer.exact_leaf_evaluations)
