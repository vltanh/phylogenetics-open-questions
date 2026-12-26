"""Check the frontier against a vertex-deletion partition recurrence."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from ensemble import matching_marginals


def deletion_oracle(size, edges):
    @cache
    def partition(vertices):
        if not vertices:
            return Fraction(1)
        first = min(vertices)
        rest = vertices - {first}
        return partition(rest) + sum(
            edges.get((first, second), 0) * partition(rest - {second})
            for second in rest
        )

    positions = frozenset(range(size))
    total = partition(positions)
    return total, {
        (a, b): weight * partition(positions - {a, b}) / total
        for (a, b), weight in edges.items() if weight
    }


def main():
    rng = Random(1676)
    for size in range(15):
        for span in (0, 1, 2, 3, 5, size):
            for _ in range(3):
                weights = {
                    (i, j): Fraction(rng.randrange(6), rng.randrange(1, 10))
                    for i, j in combinations(range(size), 2)
                    if j - i <= span and rng.randrange(2)
                }
                total, probabilities = matching_marginals(size, weights)
                assert (total, probabilities) == deletion_oracle(size, weights)
                for position in range(size):
                    assert sum(p for pair, p in probabilities.items() if position in pair) <= 1
    print("PASS: independent deletion partition and edge-contraction marginals")


if __name__ == "__main__":
    main()
