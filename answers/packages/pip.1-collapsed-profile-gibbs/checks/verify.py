#!/usr/bin/env python3
"""Compare exact Gibbs tracing with independently enumerated profile merges."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import comb, factorial
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from profile_gibbs import ProfileMerge, weighted_choice


def enumerate_paths(lengths, column_weight):
    def extend(pos, path, weight):
        if pos == lengths:
            yield path, weight
            return
        for inc in product(*(range(1 + (pos[i] < n)) for i, n in enumerate(lengths))):
            if not any(inc):
                continue
            nxt = tuple(a+b for a,b in zip(pos, inc, strict=True))
            yield from extend(nxt, path + (inc,), weight * column_weight(nxt, inc))

    yield from extend((0,) * len(lengths), (), F(1))


def backtrace_law(merge):
    def descend(pos, degree, suffix, mass):
        if pos == merge.initial:
            assert degree == 0
            law[suffix] += mass
            return
        weights = list(merge.backtrace_options(pos, degree))
        assert sum(w for _, w in weights) == merge.forward[pos][degree]
        for (pred, move, d), weight in weights:
            if weight:
                descend(pred, d, (move,) + suffix, mass * weight / merge.forward[pos][degree])

    law = defaultdict(F)
    for degree, w in enumerate(merge.final_weights):
        if w:
            descend(merge.lengths, degree, (), F(w) / merge.partition)
    return law


rng = Random(1164)
particles = 0
configs = 0
for dims in ((0, 0), (0, 3), (2, 1), (3, 3), (2, 1, 2), (1, 1, 1, 1), (1, 1, 2, 1)):
    weights = {}
    for pos in product(*(range(1 + n) for n in dims)):
        for move in product((0, 1), repeat=len(dims)):
            if any(move):
                weights[pos, move] = F(rng.randrange(1, 9), rng.randrange(2, 12))

    def column_weight(pos, move):
        return weights[pos, move]

    for outside, r in product((0, 3, 20), (0, 1, 2, 4)):
        merge = ProfileMerge(dims, column_weight, r, outside)
        raw = {
            path: w * comb(outside + len(path) + r, r)
            for path, w in enumerate_paths(dims, column_weight)
        }
        assert sum(raw.values()) == merge.partition
        assert backtrace_law(merge) == {path: w/merge.partition for path,w in raw.items()}
        assert merge.sample(rng) in raw
        particles += len(raw)
        configs += 1

# A zero-weight match leaves precisely the two orders of the singleton columns.
sparse = ProfileMerge(iter((1, 1)), lambda pos, move: F(0) if all(move) else F(1), 1)
assert backtrace_law(sparse) == {
    ((1, 0), (0, 1)): F(1, 2),
    ((0, 1), (1, 0)): F(1, 2),
}
try:
    ProfileMerge((1, 1), lambda pos, move: F(0)).sample(rng)
except ValueError as error:
    assert "zero total weight" in str(error)
else:
    raise AssertionError("A zero-mass fiber admits no posterior draw")


class Ticket:
    def __init__(self, ticket):
        self.ticket = ticket

    def randrange(self, total):
        assert total == 5
        return self.ticket


choices = [('first', F(1, 6)), ('excluded', F(0)), ('last', F(2, 3))]
assert [weighted_choice(choices, Ticket(t)) for t in range(5)] == ['first'] + ['last'] * 4


# Compare the Gamma integral with the binomial recurrence using all factorials.
for ell, width, r in product(range(7), repeat=3):
    all_columns = ell + width
    beta, exposure = F(7, 3), F(18, 5)
    b = beta + exposure
    for column_product in (F(1), F(9, 11) ** all_columns):
        # The input weights here are unscaled column intensities H p(c).
        integral = (beta ** (r + 1) * factorial(all_columns + r) * column_product
                    / (factorial(r) * factorial(all_columns) * b ** (all_columns + r + 1)))
        reduced = (beta / b) ** (r + 1) * comb(all_columns + r, r) * column_product / b ** all_columns
        assert integral == reduced

# One-symbol PIP with unit deletion rate and survival 1/2 on each tip edge.
# Nonempty column intensities include the root atom and the pendant insertions.
survival = F(1, 2)
both = survival ** 2
one = survival * (1-survival) + 1-survival
updated_rate = F(1, 4) + both + 2*one
singletons = ProfileMerge((1, 1), lambda pos, move: (both if all(move) else one) / updated_rate)
assert singletons.partition == F(13, 32)
assert backtrace_law(singletons) == {
    ((1, 1),): F(4, 13),
    ((1, 0), (0, 1)): F(9, 26),
    ((0, 1), (1, 0)): F(9, 26),
}
assert (F(8)**2 / factorial(2)) / F(8) == 4
# Compare candidate topology normalizers with direct integrals across paths.
def check_topology_block():
    shape_offset, beta, dims = 2, F(3, 5), (1, 1, 1, 1)
    candidates = (
        (F(1, 3), F(8, 3), (F(1, 2), F(1, 4))),
        (F(1, 2), F(7, 4), (F(3, 5), F(2, 9))),
        (F(1, 6), F(3), (F(5, 6), F(1, 3))),
    )
    for candidate, (prior, exposure, outside) in enumerate(candidates):
        rate = beta + exposure

        def intensity(pos, move):
            active = sum((i+1)*step for i,step in enumerate(move))
            return F(1+active+candidate, 20)

        merge = ProfileMerge(dims, lambda pos, move: intensity(pos, move)/rate,
                             shape_offset, len(outside))
        outside_product = outside[0]*outside[1]
        calculated = prior*(beta/rate)**(shape_offset+1)*outside_product
        calculated *= merge.partition/rate**len(outside)
        direct = F(0)
        for path, column_product in enumerate_paths(dims, intensity):
            n = len(outside)+len(path)
            direct += (beta**(shape_offset+1)*factorial(n+shape_offset)*column_product
                       / (factorial(shape_offset)*factorial(n)*rate**(n+shape_offset+1)))
        assert calculated == prior*outside_product*direct


check_topology_block()
print(f'PASS: {configs} profile/shape/outside cases, {particles} exact path probabilities,')
print('      686 Gamma-integral identities, and an exact two-leaf PIP example.')
print('      Zero-mass handling, exact random tickets, and topology normalizers passed.')
