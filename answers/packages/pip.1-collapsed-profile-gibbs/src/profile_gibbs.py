"""Exact column-merge law after collapsing a Gamma insertion rate.

A caller supplies full-tree column weights already divided by the
updated rate parameter. The lattice and polynomial arithmetic are
independent of the choice of finite-state column model.
"""
from fractions import Fraction
from itertools import product
from math import comb, lcm
from operator import index


class ProfileMerge:
    """A nonempty subset of the fixed profiles advances by one column per step."""

    def __init__(self, lengths, column_weight, shape_offset=0, outside_width=0):
        self.lengths = tuple(map(index, lengths))
        shape_offset = index(shape_offset)
        outside_width = index(outside_width)
        if any(n < 0 for n in self.lengths) or shape_offset < 0 or outside_width < 0:
            raise ValueError("profile lengths, shape offset and outside width must be nonnegative")
        self.width = shape_offset + 1
        self.outside_slots = outside_width + shape_offset
        self.moves = [move for move in product((0, 1), repeat=len(self.lengths)) if any(move)]
        first = (0,) * len(self.lengths)
        self.forward = {first: [1] + [0] * shape_offset}
        self.arcs = {}
        for pos in product(*(range(n + 1) for n in self.lengths)):
            if pos == first:
                continue
            value = [0] * self.width
            incoming = []
            for move in self.moves:
                if any(bit > p for bit, p in zip(move, pos, strict=True)):
                    continue
                pred = tuple(p - bit for p, bit in zip(pos, move, strict=True))
                w = column_weight(pos, move)
                if w < 0:
                    raise ValueError("column weights must be nonnegative")
                incoming.append((pred, move, w))
                prev = self.forward[pred]
                value[0] += w * prev[0]
                for k in range(1, self.width):
                    value[k] += w * (prev[k] + prev[k - 1])
            self.forward[pos] = value
            self.arcs[pos] = incoming
        self.initial = first
        self.final_weights = [
            coefficient * comb(self.outside_slots, shape_offset - k)
            for k, coefficient in enumerate(self.forward[self.lengths])
        ]
        self.partition = sum(self.final_weights)

    def backtrace_options(self, pos, degree):
        for pred, move, weight in self.arcs[pos]:
            prev = self.forward[pred]
            yield (pred, move, degree), weight * prev[degree]
            if degree:
                yield (pred, move, degree - 1), weight * prev[degree - 1]

    def sample(self, rng):
        """Exact random traceback for rational weights."""
        if not self.partition:
            raise ValueError("the conditional fiber has zero total weight")
        degree = weighted_choice(list(enumerate(self.final_weights)), rng)
        pos = self.lengths
        path = []
        while pos != self.initial:
            pos, move, degree = weighted_choice(list(self.backtrace_options(pos, degree)), rng)
            path.append(move)
        return tuple(reversed(path))


def weighted_choice(options, rng):
    values = [Fraction(weight) for _, weight in options]
    den = lcm(*(weight.denominator for weight in values))
    counts = [int(weight * den) for weight in values]
    draw = rng.randrange(sum(counts))
    for (option, _), count in zip(options, counts, strict=True):
        if draw < count:
            return option
        draw -= count
    raise AssertionError('Weight totals and random draw disagree')
