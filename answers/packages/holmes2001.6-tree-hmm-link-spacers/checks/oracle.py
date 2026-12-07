#!/usr/bin/env python3
"""Exact two-tip likelihoods using an emitting automaton and silent closure."""

from fractions import Fraction as F
from itertools import product

from verify import ALPHABET, CLASSES, INITIAL, RAILS, TRANSITION, column, spacer, table


LEADING = 2
SILENT = (None, None)


def inverse(matrix):
    size = len(matrix)
    rows = [row[:] + [F(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    for i in range(size):
        pivot = next(j for j in range(i, size) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        scale = rows[i][i]
        rows[i] = [x / scale for x in rows[i]]
        for j in range(size):
            if j != i and rows[j][i]:
                scale = rows[j][i]
                rows[j] = [x - scale * y for x, y in zip(rows[j], rows[i])]
    return [row[size:] for row in rows]


def machine(theta):
    states = [(phase, c, rails) for phase, c, rails in product(
        ("insert", "read", "site"), range(3), RAILS
    ) if phase != "site" or c != LEADING]
    indices = {state: i for i, state in enumerate(states)}
    edges = [[] for _ in states]
    stops = [F(0) for _ in states]

    def add(i, target, labels, weight):
        if weight:
            edges[i].append((indices[target], labels, weight))

    for i, (phase, c, rails) in enumerate(states):
        if phase == "site":
            for successor, output in product(RAILS, product((None, *ALPHABET), repeat=2)):
                add(i, ("insert", c, successor), output, column(c, rails, successor, output))
            continue
        rho = (F(1, 2), F(2, 3), F(1, 2))[c]
        survival = (F(1, 4), F(1, 8), F(1, 4))[c]
        probability = CLASSES[c][2] if c != LEADING else F(1, 2)
        letters = dict(zip(ALPHABET, (probability, 1 - probability)))
        dead = 1 / (2 - rho)
        beta = rho * dead
        if phase == "insert":
            for a, weight in letters.items():
                add(i, ("insert", c, rails), (None, a), beta * weight)
            add(i, ("read", c, rails), SILENT, 1 - beta)
            continue
        for a, ancestral in letters.items():
            add(i, ("read", c, rails), (a, None), rho * ancestral * dead)
            for b, descendant in letters.items():
                substitution = F(3, 7) * (a == b) + F(4, 7) * descendant
                first = survival * substitution + (1 - survival - dead) * descendant
                add(i, ("insert", c, rails), (a, b), rho * ancestral * first)
        stops[i] = (1 - theta) * (1 - rho)
        classes = INITIAL if c == LEADING else TRANSITION[c]
        for next_class, probability in enumerate(classes):
            add(i, ("site", next_class, rails), SILENT, probability * theta * (1 - rho))

    silent_system = [[F(i == j) for j in range(len(states))] for i in range(len(states))]
    for i, row in enumerate(edges):
        assert stops[i] + sum(weight for _, _, weight in row) == 1
        for j, labels, weight in row:
            if labels == SILENT:
                silent_system[i][j] -= weight
    closure = inverse(silent_system)
    assert all(value >= 0 for row in closure for value in row)
    return indices["insert", LEADING, (True, True)], edges, stops, closure


def likelihood(words, automaton):
    start, edges, stops, closure = automaton
    full = tuple(map(len, words))
    prefixes = product(*(range(length, -1, -1) for length in full))
    backward = {}
    for prefix in prefixes:
        rhs = stops[:] if prefix == full else [F(0) for _ in stops]
        for i, row in enumerate(edges):
            for j, labels, weight in row:
                if labels == SILENT:
                    continue
                if all(a is None or (pos < len(w) and w[pos] == a)
                       for a, pos, w in zip(labels, prefix, words)):
                    successor = tuple(pos + (a is not None) for a, pos in zip(labels, prefix))
                    rhs[i] += weight * backward[successor][j]
        backward[prefix] = [sum(x * y for x, y in zip(row, rhs)) for row in closure]
    return backward[0, 0][start]


if __name__ == "__main__":
    theta = F(1, 3)
    geometric = machine(theta)
    no_scaffold = machine(F(0))
    for words in (("", ""), ("a", "b"), ("aa", "ab"), ("b", "aa")):
        assert likelihood(words, no_scaffold) == spacer(LEADING, *words)
        total = likelihood(words, geometric)
        cap = 4
        enumerated = sum((1 - theta) * theta**n * table(words, n) for n in range(cap + 1))
        assert 0 <= total - enumerated <= theta**(cap + 1)
    print("Exact emitting automaton and silent closure passed the scaffold-length checks.")
