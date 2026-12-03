"""Exact multi-sequence likelihood in a directional block model."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod


@dataclass(frozen=True)
class Model:
    # Root is node 0. Each nonroot node is labelled after its parent.
    parent: tuple[int, ...]
    survival: tuple[Fraction, ...]
    insertion: tuple[Fraction, ...]
    continuation: Fraction
    ancestral_length: tuple[Fraction, ...]
    inserted_length: tuple[Fraction, ...]
    letters: dict[str, Fraction]
    substitution: tuple[dict[tuple[str, str], Fraction], ...]

    def children(self):
        return tuple(
            tuple(i for i, parent in enumerate(self.parent) if parent == node)
            for node in range(len(self.parent))
        )


def survival_patterns(model, deletion_marks=None):
    """One leaf-set law per origin. A loss on an edge is counted only when entered."""
    children = model.children()
    marks = deletion_marks or (1,) * len(children)
    patterns = [None] * len(children)
    for node in reversed(range(len(children))):
        present = {frozenset(): 1} if children[node] else {frozenset((node,)): 1}
        for child in children[node]:
            offspring = Counter({s: model.survival[child] * p for s, p in patterns[child].items()})
            offspring[frozenset()] += (1 - model.survival[child]) * marks[child]
            combined = Counter()
            for (a, p), (b, q) in product(present.items(), offspring.items()):
                combined[a | b] += p * q
            present = combined
        patterns[node] = present
    return patterns


def emission_calculator(model):
    children = model.children()
    symbols = tuple(model.letters)

    @cache
    def column(origin, observations):
        leaf_symbol = dict(observations)

        @cache
        def given(node, symbol):
            if not children[node]:
                return int(node not in leaf_symbol or leaf_symbol[node] == symbol)
            return prod(
                sum(model.substitution[child][symbol, letter] * given(child, letter) for letter in symbols)
                for child in children[node]
            )

        return sum(model.letters[symbol] * given(origin, symbol) for symbol in symbols)

    return column


def positive_block(origin, index, source, support, masses, sequences, leaves, column):
    """Convolve one nonempty block into the indexed cell."""
    total = 0
    for leaf_subset, probability in support:
        bound = min(len(masses), *(index[i] for i in leaf_subset))
        previous = list(index)
        residue_weight = 1
        for k in range(1, bound + 1):
            for i in leaf_subset:
                previous[i] = index[i] - k
            observations = tuple((leaves[i], sequences[i][previous[i]]) for i in leaf_subset)
            residue_weight *= column(origin, observations)
            total += probability * masses[k - 1] * residue_weight * source.get(tuple(previous), 0)
    return total


def forward(model, sequences, order=None, deletion_marks=None, insertion_marks=None):
    """Marginalize the ordered block histories for an unaligned leaf-string tuple."""
    children = model.children()
    nodes = len(children)
    leaves = tuple(i for i in range(nodes) if not children[i])
    if len(leaves) != len(sequences):
        raise ValueError("supply one sequence per leaf in node order")
    order = tuple(range(nodes)) if order is None else tuple(order)
    if sorted(order) != list(range(nodes)):
        raise ValueError("origin order must list each node once")
    position = {node: i for i, node in enumerate(order)}
    if any(position[model.parent[i]] > position[i] for i in range(1, nodes)):
        raise ValueError("ancestors must precede their descendants")

    leaf_index = {leaf: i for i, leaf in enumerate(leaves)}
    insertion_marks = insertion_marks or (1,) * nodes
    patterns = survival_patterns(model, deletion_marks)
    column = emission_calculator(model)
    silent = []
    support = []
    for origin in order:
        birth = model.insertion[origin]
        marked_birth = birth * insertion_marks[origin]
        silent.append(1 - birth + marked_birth * patterns[origin].get(frozenset(), 0))
        support.append([
            (tuple(sorted(leaf_index[i] for i in mask)), marked_birth * probability)
            for mask, probability in patterns[origin].items() if mask and probability
        ])
    q = model.continuation
    after = [prod(silent[i + 1:]) for i in range(nodes)]
    closure = 1 - q * prod(silent)
    tables = [dict() for _ in range(nodes + 1)]
    sizes = tuple(map(len, sequences))

    for index in product(*(range(n + 1) for n in sizes)):
        positive = []
        for h, origin in enumerate(order):
            masses = model.ancestral_length if origin == 0 else model.inserted_length
            positive.append(positive_block(
                origin, index, tables[h], support[h], masses, sequences, leaves, column
            ))

        tables[0][index] = (int(not any(index)) + q * sum(w * b for w, b in zip(after, positive))) / closure
        for h, (stay, step) in enumerate(zip(silent, positive)):
            tables[h + 1][index] = stay * tables[h][index] + step

    return (1 - q) * tables[0][sizes]
