"""Exact rational implementation of the PIP alignment-extension proposal."""

from fractions import Fraction
from math import factorial, lcm


class Extension:
    """The common exp(-Lambda) factor is excluded from normalizer."""

    def __init__(self, old, new, old_rows, intensity):
        self.end = len(old), len(new)
        self.table = {(0, 0, 0): Fraction(1)}
        self.old_only = tuple(c + "-" for c in old)
        self.new_only = tuple("-" * old_rows + b for b in new)
        self.intensity = intensity
        self.old = old
        self.new = new
        m, length = self.end
        for i in range(m + 1):
            for j in range(length + 1):
                for r in range(min(i, j) + 1):
                    if i or j:
                        self.table[i, j, r] = sum(
                            (mass for _, _, mass in self.predecessors((i, j, r))),
                            Fraction(0),
                        )
        self.endpoints = [
            ((m, length, r), self.table[m, length, r] / factorial(m + length - r))
            for r in range(min(m, length) + 1)
        ]
        self.normalizer = sum((mass for _, mass in self.endpoints), Fraction(0))

    def predecessors(self, state):
        i, j, r = state
        options = []
        if i:
            options.append(((i - 1, j, r), self.old_only[i - 1]))
        if j:
            options.append(((i, j - 1, r), self.new_only[j - 1]))
        if i and j and r:
            options.append(((i - 1, j - 1, r - 1), self.old[i - 1] + self.new[j - 1]))
        return [
            (prev, column, self.table[prev] * self.intensity(column))
            for prev, column in options
            if self.table.get(prev, 0) > 0
        ]

    def draw(self, rng):
        state = categorical(self.endpoints, rng)
        reversed_columns = []
        while state != (0, 0, 0):
            state, column = categorical(
                [((prev, col), mass) for prev, col, mass in self.predecessors(state)],
                rng,
            )
            reversed_columns.append(column)
        return tuple(reversed(reversed_columns))


def categorical(weighted, rng):
    scale = lcm(*(weight.denominator for _, weight in weighted))
    integers = [(value, weight.numerator * (scale // weight.denominator))
                for value, weight in weighted]
    ticket = rng.randrange(sum(weight for _, weight in integers))
    for value, weight in integers:
        if ticket < weight:
            return value
        ticket -= weight
    raise AssertionError("categorical ticket outside cumulative support")
