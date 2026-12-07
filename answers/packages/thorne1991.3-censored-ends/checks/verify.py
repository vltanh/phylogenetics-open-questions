"""Compare silent-closure likelihoods with exact independent crop marginals."""

from collections import defaultdict, deque
from fractions import Fraction as F
from itertools import product


def channel(phase, letter, skip, retain):
    if not letter:
        return [(phase, "", F(1))]
    if phase == 0:
        return [(0, "", skip), (1, letter, 1 - skip)]
    if phase == 1:
        return [(1, letter, retain), (2, "", 1 - retain)]
    return [(2, "", F(1))]


def compose(rows, stops, start, protocols):
    initial = (start, 0, 0)
    pending = deque([initial])
    states = {initial: 0}
    edges = []
    terminal = []
    while pending:
        state, left, right = pending.popleft()
        terminal.append(stops[state])
        outgoing = []
        for target, a, b, weight in rows[state]:
            for (left_next, x, px), (right_next, y, py) in product(
                channel(left, a, *protocols[0]), channel(right, b, *protocols[1])
            ):
                value = weight * px * py
                if value == 0:
                    continue
                successor = (target, left_next, right_next)
                if successor not in states:
                    states[successor] = len(states)
                    pending.append(successor)
                outgoing.append((states[successor], x, y, value))
        edges.append(outgoing)
    return edges, terminal


def inverse_silent(edges):
    size = len(edges)
    augmented = [[F(i == j) for j in range(size)] * 2 for i in range(size)]
    for i, row in enumerate(edges):
        for j, x, y, value in row:
            if not x and not y:
                augmented[i][j] -= value
    for i in range(size):
        pivot = next((j for j in range(i, size) if augmented[j][i]), None)
        if pivot is None:
            raise ValueError("The reachable silent system is singular")
        augmented[i], augmented[pivot] = augmented[pivot], augmented[i]
        factor = augmented[i][i]
        augmented[i] = [value / factor for value in augmented[i]]
        for j, row in enumerate(augmented):
            if j != i and row[i]:
                augmented[j] = [x - row[i] * y for x, y in zip(row, augmented[i])]
    return [row[size:] for row in augmented]


def likelihood(edges, stops, closure, left, right):
    size = len(edges)
    full = (len(left), len(right))
    table = {}
    for i, j in product(range(full[0], -1, -1), range(full[1], -1, -1)):
        rhs = list(stops) if (i, j) == full else [F(0)] * size
        for state, row in enumerate(edges):
            for successor, x, y, weight in row:
                if (x or y) and left.startswith(x, i) and right.startswith(y, j):
                    rhs[state] += weight * table[i + len(x), j + len(y)][successor]
        table[i, j] = [sum(x * y for x, y in zip(row, rhs)) for row in closure]
    return table[0, 0][0]


def crop_distribution(word, skip, retain):
    counts = defaultdict(F)
    counts[""] = skip ** len(word)
    for start in range(len(word)):
        beginning = skip ** start * (1 - skip)
        for stop in range(start + 1, len(word) + 1):
            ending = 1 if stop == len(word) else 1 - retain
            counts[word[start:stop]] += beginning * retain ** (stop - start - 1) * ending
    assert sum(counts.values()) == 1
    return counts


def verify():
    transitions = [
        [(1, "A", "", F(2, 5)), (2, "B", "A", F(3, 5))],
        [(3, "B", "B", F(1, 2)), (3, "", "A", F(1, 2))],
        [(3, "", "B", F(1))],
        [],
    ]
    joint = {
        ("AB", "B"): F(1, 5), ("A", "A"): F(1, 5), ("B", "AB"): F(3, 5)
    }
    protocols = [(F(0), F(1)), (F(1), F(1)), (F(0), F(0)), (F(1, 3), F(2, 5))]
    words = ["", "A", "B", "AA", "AB", "BA", "BB"]
    for left, right in product(protocols, repeat=2):
        edges, stops = compose(transitions, [F(0), F(0), F(0), F(1)], 0, (left, right))
        closure = inverse_silent(edges)
        expected = defaultdict(F)
        for (u, v), mass in joint.items():
            for (x, px), (y, py) in product(
                crop_distribution(u, *left).items(), crop_distribution(v, *right).items()
            ):
                expected[x, y] += mass * px * py
        assert sum(expected.values()) == 1
        for x, y in product(words, repeat=2):
            assert likelihood(edges, stops, closure, x, y) == expected[x, y]
    # A genuine silent self-loop arises when the censoring channels suppress a paired emission.
    emissions = [[(0, "A", "A", F(3, 4))]]
    edges, stops = compose(emissions, [F(1, 4)], 0, ((F(1), F(1)), (F(1), F(1))))
    assert likelihood(edges, stops, inverse_silent(edges), "", "") == 1
    edges, stops = compose(emissions, [F(1, 4)], 0, ((F(1, 2), F(1)), (F(1), F(1))))
    closure = inverse_silent(edges)
    for length in range(6):
        expected = F(2, 5) if length == 0 else F(1, 5) * F(3, 4) ** length
        assert likelihood(edges, stops, closure, "A" * length, "") == expected
    print("The silent-closure recurrence agrees with exact crop marginals and geometric tails.")


if __name__ == "__main__":
    verify()
