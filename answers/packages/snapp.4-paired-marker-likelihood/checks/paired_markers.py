"""Small-instance likelihood reference for phased, linked binary markers."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import ceil, exp
from typing import NamedTuple

TYPES = ((0, None), (1, None), (None, 0), (None, 1), *product(range(2), repeat=2))
INDEX = {kind: i for i, kind in enumerate(TYPES)}


class Rates(NamedTuple):
    coalescence: Fraction
    recombination: Fraction
    mutation_a: Fraction
    mutation_b: Fraction


@dataclass(frozen=True)
class Branch:
    duration: float
    rates: Rates
    children: tuple = ()
    observed: tuple = ()


def counts(lineages):
    frequencies = Counter(lineages)
    return tuple(frequencies[kind] for kind in TYPES)


def locus_counts(state):
    return state[0] + state[1] + sum(state[4:]), state[2] + state[3] + sum(state[4:])


def add_delta(state, remove, insert):
    counts = list(state)
    for i in remove:
        counts[i] -= 1
    for i in insert:
        counts[i] += 1
    return tuple(counts)


def transition_rates(state, rates):
    """Return rates indexed by the resulting count vector, with None for failure."""
    coal, recomb, *mutation = rates
    result = Counter()
    for i, lineage in enumerate(TYPES):
        number = state[i]
        if not number:
            continue
        for pos, allele in enumerate(lineage):
            if allele is not None and mutation[pos]:
                alternate = list(lineage)
                alternate[pos] = 1 - allele
                target = add_delta(state, (i,), (INDEX[tuple(alternate)],))
                result[target] += number * mutation[pos]
        a, b = lineage
        if a is not None and b is not None and recomb:
            target = add_delta(state, (i,), (INDEX[a, None], INDEX[None, b]))
            result[target] += number * recomb
    for i, j in combinations_with_replacement(range(len(TYPES)), 2):
        pairs = state[i] * state[j] if i != j else state[i] * (state[i] - 1) // 2
        if not pairs:
            continue
        left, right = TYPES[i], TYPES[j]
        conflict = any(
            a is not None and b is not None and a != b for a, b in zip(left, right)
        )
        target = None
        if not conflict:
            merged = tuple(a if a is not None else b for a, b in zip(left, right))
            target = add_delta(state, (i, j), (INDEX[merged],))
        result[target] += pairs * coal
    return result


def reachable(initial, rates, terminal=lambda state: False):
    pending = list(initial)
    rows = {}
    while pending:
        state = pending.pop()
        if state in rows:
            continue
        moves = {} if terminal(state) else transition_rates(state, rates)
        rows[state] = moves
        pending.extend(
            target for target in moves if target is not None and target not in rows
        )
    return rows


def edge_action(message, duration, rates, terms=18):
    """Apply a finite-population semigroup by truncated uniformization.

    Each substep has Poisson mean at most one. Truncation leaves out the
    Poisson mass above terms. Floating-point arithmetic also introduces
    roundoff.
    """
    rows = reachable(message, rates)
    exits = {state: sum(row.values()) for state, row in rows.items()}
    rate = max(exits.values(), default=0)
    if not rate or not duration:
        return message
    steps = ceil(float(rate) * duration)
    mean = float(rate) * duration / steps
    for _ in range(steps):
        vector = message
        coefficient = exp(-mean)
        output = Counter(
            {state: value * coefficient for state, value in vector.items()}
        )
        for degree in range(1, terms + 1):
            following = Counter()
            for state, mass in vector.items():
                following[state] += mass * float(1 - exits[state] / rate)
                for target, speed in rows[state].items():
                    if target is not None:
                        following[target] += mass * float(speed / rate)
            vector = following
            coefficient *= mean / degree
            for state, mass in vector.items():
                output[state] += coefficient * mass
        message = output
    return message


def join(left, right):
    result = Counter()
    for x, first_mass in left.items():
        for y, second_mass in right.items():
            result[tuple(a + b for a, b in zip(x, y))] += first_mass * second_mass
    return result


def subtree_message(branch):
    if branch.children:
        message = {counts(()): 1}
        for child in branch.children:
            message = join(message, subtree_message(child))
    else:
        message = {counts(branch.observed): 1}
    return edge_action(message, branch.duration, branch.rates)


def solve_linear(matrix):
    """Solve a rational augmented system by Gaussian elimination."""
    for column in range(len(matrix)):
        pivot_index = next(i for i in range(column, len(matrix)) if matrix[i][column])
        matrix[column], matrix[pivot_index] = matrix[pivot_index], matrix[column]
        pivot_row = matrix[column]
        pivot = pivot_row[column]
        matrix[column] = pivot_row = [value / pivot for value in pivot_row]
        for i, row in enumerate(matrix):
            if i != column and row[column]:
                factor = row[column]
                matrix[i] = [
                    value - factor * reference
                    for value, reference in zip(row, pivot_row)
                ]
    return [row[-1] for row in matrix]


def root_values(arrivals, rates, observed):
    """Return exact root likelihoods for reachable arrivals at rational rates."""
    observed = tuple(map(int, observed))
    factor = Fraction(1, 2 ** sum(observed))

    def terminal(state):
        return locus_counts(state) == observed

    rows = reachable(arrivals, rates, terminal)
    states = [state for state in rows if not terminal(state)]
    position = {state: i for i, state in enumerate(states)}
    matrix = []
    for state in states:
        row = [Fraction(0) for _ in range(len(states) + 1)]
        row[position[state]] = sum(rows[state].values())
        for target, speed in rows[state].items():
            if target is not None:
                if terminal(target):
                    row[-1] += speed * factor
                else:
                    row[position[target]] -= speed
        matrix.append(row)
    answers = dict(zip(states, solve_linear(matrix)))
    return {state: factor if terminal(state) else answers[state] for state in arrivals}


def likelihood(children, rates):
    """Read child branches of the root, or use one zero-duration branch for one population."""
    message = {counts(()): 1}
    for child in children:
        message = join(message, subtree_message(child))
    observed = tuple(bool(n) for n in locus_counts(next(iter(message))))
    probabilities = root_values(message, rates, observed)
    return sum(mass * probabilities[state] for state, mass in message.items())
