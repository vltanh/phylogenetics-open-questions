"""Exact pair-HMM likelihoods and counterpart posteriors for rational crop channels."""

from collections import defaultdict
from fractions import Fraction
from itertools import product
from typing import NamedTuple


class FullEdge(NamedTuple):
    origin: int
    target: int
    letters: tuple
    weight: Fraction


class ProjectedEdge(NamedTuple):
    origin: int
    target: int
    output: tuple
    status: tuple
    weight: Fraction


def combine(initial, stop, full_edges, observers):
    """Observer is (initial, moves), with moves(state, letter) yielding (state, keep, weight)."""
    states = list(product(range(len(initial)), *(range(len(obs[0])) for obs in observers)))
    indices = {state: index for index, state in enumerate(states)}
    start = [initial[s] * observers[0][0][a] * observers[1][0][b] for s, a, b in states]
    finish = [stop[s] for s, _, _ in states]
    transitions = defaultdict(list)
    for edge in full_edges:
        transitions[edge.origin].append(edge)

    projected = []
    for index, (s, a, b) in enumerate(states):
        for edge in transitions[s]:
            options = []
            for observer, state, letter in zip(observers, (a, b), edge.letters, strict=True):
                options.append([(state, False, 1)] if letter is None else observer[1](state, letter))
            for (next_a, keep_a, wa), (next_b, keep_b, wb) in product(*options):
                weight = edge.weight * wa * wb
                if not weight:
                    continue
                kept = (keep_a, keep_b)
                output = tuple(letter if keep else None
                               for letter, keep in zip(edge.letters, kept, strict=True))
                status = []
                for tape, keep in enumerate(kept):
                    other = 1 - tape
                    if not keep:
                        status.append(None)
                    elif kept[other]:
                        status.append("paired")
                    elif edge.letters[other] is None:
                        status.append("absent")
                    else:
                        status.append("censored")
                projected.append(ProjectedEdge(index, indices[edge.target, next_a, next_b],
                                               output, tuple(status), weight))
    return start, finish, projected


def invert(matrix):
    """Gauss-Jordan inversion over exact rationals."""
    size = len(matrix)
    rows = [list(row) + [Fraction(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    for col in range(size):
        pivot = next(i for i in range(col, size) if rows[i][col])
        rows[col], rows[pivot] = rows[pivot], rows[col]
        scale = rows[col][col]
        rows[col] = [item / scale for item in rows[col]]
        for i in range(size):
            if i != col and rows[i][col]:
                scale = rows[i][col]
                rows[i] = [a - scale * b for a, b in zip(rows[i], rows[col], strict=True)]
    return [row[size:] for row in rows]


def forward_backward(start, stop, projected, x, y):
    """Return the rational likelihood and dictionaries of status probabilities for each tape."""
    size, m, n = len(start), len(x), len(y)
    by_output = defaultdict(list)
    identity_minus_silent = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    for edge in projected:
        if edge.output == (None, None):
            identity_minus_silent[edge.origin][edge.target] -= edge.weight
        else:
            by_output[edge.output].append(edge)
    closure = invert(identity_minus_silent)

    def zero_row():
        return [Fraction(0)] * size

    def possible_moves(i, j):
        if i < m:
            yield 1, 0, by_output[x[i], None]
        if j < n:
            yield 0, 1, by_output[None, y[j]]
        if i < m and j < n:
            yield 1, 1, by_output[x[i], y[j]]

    forward = [[zero_row() for _ in range(n + 1)] for _ in range(m + 1)]
    forward[0][0] = list(start)
    for i in range(m + 1):
        for j in range(n + 1):
            incoming = forward[i][j]
            row = [sum(incoming[p] * closure[p][q] for p in range(size)) for q in range(size)]
            forward[i][j] = row
            for di, dj, edges in possible_moves(i, j):
                for edge in edges:
                    forward[i + di][j + dj][edge.target] += row[edge.origin] * edge.weight

    backward = [[zero_row() for _ in range(n + 1)] for _ in range(m + 1)]
    for i in range(m, -1, -1):
        for j in range(n, -1, -1):
            exits = list(stop) if (i, j) == (m, n) else zero_row()
            for di, dj, edges in possible_moves(i, j):
                for edge in edges:
                    exits[edge.origin] += edge.weight * backward[i + di][j + dj][edge.target]
            backward[i][j] = [sum(closure[p][q] * exits[q] for q in range(size))
                              for p in range(size)]

    likelihood = sum(a * b for a, b in zip(forward[m][n], stop, strict=True))
    assert likelihood == sum(a * b for a, b in zip(start, backward[0][0], strict=True))
    if not likelihood:
        return likelihood, None

    tallies = [defaultdict(Fraction), defaultdict(Fraction)]
    for i in range(m + 1):
        for j in range(n + 1):
            for di, dj, edges in possible_moves(i, j):
                for edge in edges:
                    weight = (forward[i][j][edge.origin] * edge.weight
                              * backward[i + di][j + dj][edge.target] / likelihood)
                    for tape, position in enumerate((i + 1, j + 1)):
                        if edge.status[tape] is not None and weight:
                            tallies[tape][position, edge.status[tape]] += weight
    return likelihood, tuple(dict(tally) for tally in tallies)


def full_observer():
    return (1,), lambda _state, _letter: [(0, True, 1)]


def crop_observer(start, stop):
    def moves(state, _letter):
        if state == 0:
            return [(0, False, 1 - start), (1, True, start)]
        if state == 1:
            return [(1, True, 1 - stop), (2, False, stop)]
        return [(2, False, 1)]
    return (1, 0, 0), moves
