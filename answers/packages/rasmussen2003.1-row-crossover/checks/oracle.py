"""Check synthetic probability rows and stopping rules with exact arithmetic."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

from verify import normalize, npoint_children, row_children, trap_and_counterexample


class FixedCuts:
    def __init__(self, cuts, initial):
        self.cuts = cuts
        self.initial = initial

    def sample(self, boundaries, count):
        assert count == len(self.cuts) and set(self.cuts) <= set(boundaries)
        return self.cuts

    def getrandbits(self, count):
        assert count == 1
        return self.initial


def check_row_cuts():
    widths = (2, 1, 4, 3)
    first = tuple(tuple(Fraction(j + 1, 2 * width) for j in range(width)) for width in widths)
    second = tuple(tuple(Fraction(width - j, width) for j in range(width)) for width in widths)
    boundaries = range(1, len(widths))
    for count in range(len(boundaries) + 1):
        for cuts, first_bit in product(combinations(boundaries, count), (False, True)):
            chosen = tuple(first_bit ^ (sum(cut <= r for cut in cuts) % 2 == 1)
                           for r in range(len(widths)))
            children = npoint_children(first, second, count, FixedCuts(cuts, first_bit))
            assert children == row_children(first, second, chosen)
            assert tuple(normalize(child) for child in children) == row_children(
                normalize(first), normalize(second), chosen
            )


def check_split_rows():
    for width in range(1, 6):
        masses = tuple(tuple(Fraction(j == i) for j in range(width)) for i in range(width))
        u = tuple(Fraction(1, width) for _ in range(width))
        scaled = tuple(Fraction(1, 2) * x for x in u)
        for mask in product((False, True), repeat=width):
            constant = all(bit == mask[0] for bit in mask)

            def mix(first, second):
                return tuple((b if bit else a) for a, b, bit in zip(first, second, mask, strict=True))

            closed = all(sum(mix(first, second)) == 1 for first, second in product(masses, repeat=2))
            assert closed == constant
            assert (normalize((mix(scaled, u),))[0] == u) == constant


def supports(weights):
    return tuple(frozenset(j for j, weight in enumerate(row) if weight > 0) for row in weights)


def absorption_oracle(weights, terminal):
    """A reachable state must have a positive probability of hitting by step |V|."""
    size = len(weights)
    # A lazy chain has the same reachability and permits waiting at every state.
    matrix = [[(weight + Fraction(i == j)) / 2 for j, weight in enumerate(row)]
              for i, row in enumerate(normalize(weights))]
    matrix[terminal] = [Fraction(j == terminal) for j in range(size)]
    columns = tuple(zip(*matrix))
    power = matrix
    for _ in range(size - 1):
        power = [
            [sum(a * b for a, b in zip(row, column, strict=True)) for column in columns]
            for row in power
        ]
    return tuple(all(prob == 0 or power[j][terminal] > 0 for j, prob in enumerate(row))
                 for row in power)


def check_absorption():
    rng = Random(1273)
    assert trap_and_counterexample(({1}, {1}, {1}), ({1}, {1}, {1}), 2, 2) == ({0, 1}, None)
    for size in range(2, 5):
        for _ in range(18):
            terminal = rng.randrange(size)
            parents = []
            for _ in range(2):
                rows = []
                for _ in range(size):
                    weights = tuple(rng.randrange(4) if rng.random() < 0.6 else 0 for _ in range(size))
                    rows.append(weights if any(weights) else (1,) + (0,) * (size - 1))
                parents.append(tuple(rows))
            child_end = {}
            for mask in product((False, True), repeat=size):
                child_end[mask] = absorption_oracle(row_children(*parents, mask)[0], terminal)
            for start in range(size):
                _, bad = trap_and_counterexample(*(supports(parent) for parent in parents), start, terminal)
                assert (bad is None) == all(safe[start] for safe in child_end.values())
                if bad is not None:
                    assert not child_end[bad][start]


if __name__ == '__main__':
    check_row_cuts()
    check_split_rows()
    check_absorption()
    print('Exact cut masks, split-row counterexamples, and finite stopping probabilities agree.')
