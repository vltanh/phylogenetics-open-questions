"""Minimum internal clade price and a maximum RF witness for complete profiles.

The command line accepts a JSON array of gene trees. A leaf is a nonnegative
integer and an internal node is an array of its children.
"""
import argparse
from collections import Counter
import json
from math import factorial
from pathlib import Path


def key(A):
    return len(A), tuple(sorted(A))


class Extensions:
    """Count unit-step paths with no positive-price strict interior state."""

    def __init__(self, support):
        self.support = sorted(support, key=key, reverse=True)
        self.cache = {}

    def count(self, A, B):
        if not A <= B:
            raise ValueError("An extension must start inside its destination.")
        if (A, B) not in self.cache:
            interior = [C for C in self.support if A < C < B]
            for start in interior + [A]:
                if (start, B) in self.cache:
                    continue
                all_paths = factorial(len(B) - len(start))
                blocked = sum(factorial(len(C) - len(start)) * self.cache[C, B]
                              for C in interior if start < C)
                assert blocked <= all_paths
                self.cache[start, B] = all_paths - blocked
        return self.cache[A, B]

    def extend(self, tree, A, B):
        """Recover a path from its last step, then attach leaves from the base."""
        reverse = []
        while A < B:
            for leaf in sorted(B - A):
                C = B - {leaf}
                if (C == A or C not in self.support) and self.count(A, C):
                    reverse.append(leaf)
                    B = C
                    break
            else:
                raise ValueError("No free interior path.")
        for leaf in reversed(reverse):
            tree = (tree, leaf)
        return tree


def minimum_price(labels, weights):
    X = frozenset(labels)
    if not X or any(type(x) is not int or x < 0 for x in X):
        raise ValueError("Supply a nonempty set of natural numbers.")
    if any(type(v) is not int or v < 0 or not A <= X for A, v in weights.items()):
        raise ValueError("Use nonnegative integer prices for subsets of the labels.")
    H = {A for A, v in weights.items() if v}
    states = {X} | {frozenset([x]) for x in X} | H
    for P in H:
        for Q in H:
            states.update((P | Q, P & Q, P ^ Q))
    states.discard(frozenset())
    paths = Extensions(H)
    table = {}
    for A in sorted(states, key=key):
        if len(A) == 1:
            table[A] = 0, next(iter(A))
            continue
        best = None
        for B, (value, sub) in table.items():
            if not B < A:
                continue
            if (best is None or value < best[0]) and paths.count(B, A):
                best = value, B, None
            C = A - B
            if C in table:
                split = value + table[C][0]
                if best is None or split < best[0]:
                    best = split, B, C
        if best is None:
            raise AssertionError("Missing represented predecessor")
        price, B, C = best
        base = table[B][1]
        tree = paths.extend(base, B, A) if C is None else (base, table[C][1])
        table[A] = price + weights.get(A, 0), tree
    return table[X]


def collect(tree, weights):
    if type(tree) is int and tree >= 0:
        A = frozenset([tree])
    elif isinstance(tree, (tuple, list)) and len(tree) == 2:
        B, C = (collect(t, weights) for t in tree)
        if not B.isdisjoint(C):
            raise ValueError("Repeated leaf within a tree.")
        A = B | C
    else:
        raise ValueError("Expected a natural number or binary fork.")
    weights[A] += 1
    return A


def maximum_rf(profile):
    weights = Counter()
    taxa = {collect(t, weights) for t in profile}
    if len(taxa) != 1:
        raise ValueError("Supply a nonempty profile on a common leaf set.")
    X, = taxa
    price, tree = minimum_price(X, weights)
    return 2 * (len(profile) * (len(X) - 1) - price), tree


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", type=Path)
    value, tree = maximum_rf(json.loads(parser.parse_args().profile.read_text()))
    print(json.dumps({"maximum_rf": value, "species": tree}))
