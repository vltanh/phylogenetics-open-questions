"""Literal finite-state quartet likelihood and representative oracles."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random

from join import cfn_patterns, grid_weights, join

SIGNS = (-1, 1)


def literal_site(fidelities, mate, pattern):
    def transition(u, v, edge):
        return (1 + u * v * fidelities[edge]) / 2

    return sum(
        F(1, 2) * transition(left, right, 4) * prod(
            transition(left if i == 0 or i == mate else right, symbol, i)
            for i, symbol in enumerate(pattern)
        )
        for left, right in product(SIGNS, repeat=2)
    )


def oracle_join(taxa, rows):
    active = {i: {i: F(1)} for i in taxa}
    last = max(active)
    moves = []
    for row in rows.values():
        assert sum(row) == 1

    def likelihood(a, b, c, d):
        sorted_taxa = tuple(sorted((a, b, c, d)))
        first = sorted_taxa[0]
        other = next(x for pair in ((a, b), (c, d)) if first in pair for x in pair if x != first)
        return rows[sorted_taxa][sorted_taxa.index(other) - 1]

    def score(pair):
        a, b = pair
        remaining = sorted(set(active) - {a, b})
        result = F(0)
        for c, d in combinations(remaining, 2):
            for reps in product(*(active[x].items() for x in (a, b, c, d))):
                labels = [x for x, _ in reps]
                result += prod(p for _, p in reps) * likelihood(*labels)
        return result

    while len(active) > 3:
        a, b = min(combinations(sorted(active), 2), key=lambda pair: (-score(pair), pair))
        last += 1
        children = active.pop(a), active.pop(b)
        active[last] = {leaf: mass / 2 for child in children for leaf, mass in child.items()}
        moves.append((a, b))
    return moves


def check_independent():
    for mate in range(1, 4):
        rates = tuple(map(F, ("2/3", "1/2", "1/3", "1/5", "4/7")))
        raw = tuple(literal_site(rates, mate, x) for x in product(SIGNS, repeat=4))
        assert cfn_patterns(rates, (0, mate)) == raw and sum(raw) == 1
    columns = [(1, -1, -1, 1), (-1, 1, 1, -1)]
    weights = grid_weights(iter(columns), iter([0]))
    assert weights == {(0, 1, 2, 3): (F(1, 3),) * 3}
    assert all(isinstance(p, F) for p in weights[(0, 1, 2, 3)])
    for fidelities, pairing in (((F(1, 2),) * 6, (0, 1)), ((F(1, 2),) * 5, (0, 4))):
        try:
            cfn_patterns(fidelities, pairing)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid quartet model was accepted")
    rng = Random(599)
    for n in range(4, 8):
        taxa = list(range(-3, n - 3))
        for _ in range(10):
            rows = {}
            for q in combinations(taxa, 4):
                counts = [rng.randrange(8) + 1 for _ in range(3)]
                rows[q] = tuple(F(x, sum(counts)) for x in counts)
            assert join(iter(taxa), rows)[1] == oracle_join(taxa, rows)


if __name__ == "__main__":
    check_independent()
    print("Independent hidden-state and representative checks passed.")
