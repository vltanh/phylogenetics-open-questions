"""Compare labelled-tree enumeration with the finite census recursion."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, prod

from verify import census_laws, examples, total_variation


def enumerate_census(matrix, branching, depth, root):
    leaf_count = branching**depth
    vertex_count = sum(branching**level for level in range(depth + 1))
    census = defaultdict(Fraction)
    for descendants in product(range(len(matrix)), repeat=vertex_count - 1):
        labels = (root, *descendants)
        probability = prod(
            matrix[labels[(v - 1) // branching]][labels[v]]
            for v in range(1, vertex_count)
        )
        if probability:
            leaves = labels[-leaf_count:]
            counts = tuple(leaves.count(i) for i in range(len(matrix) - 1))
            census[counts] += probability
    return dict(census)


def binomial_transients(branching, retention, depth):
    law = {1: Fraction(1)}
    for _ in range(depth):
        children = defaultdict(Fraction)
        for transient_parents, mass in law.items():
            trials = branching * transient_parents
            for successes in range(trials + 1):
                children[successes] += (
                    mass * comb(trials, successes) * retention**successes
                    * (1 - retention)**(trials - successes)
                )
        law = children
    return law


def main():
    for matrix in examples().values():
        for depth in range(3):
            laws = census_laws(matrix, 2, depth)
            for root, law in enumerate(laws):
                assert law == enumerate_census(matrix, 2, depth, root)
                assert sum(law.values()) == 1
        for i in range(len(matrix)):
            for j in range(i):
                sequence = [
                    total_variation(laws[i], laws[j])
                    for laws in (census_laws(matrix, 2, depth) for depth in range(3))
                ]
                assert all(later <= earlier for earlier, later in zip(sequence, sequence[1:]))

    for p in (Fraction(1, 2), Fraction(1, 3)):
        matrix = ((p, 1 - p), (0, 1))
        for depth in range(4):
            first, second = census_laws(matrix, 4, depth)
            branching = binomial_transients(4, p, depth)
            assert first == {(k,): mass for k, mass in branching.items() if mass}
            assert second == {(0,): 1}
            assert total_variation(first, second) == 1 - branching.get(0, 0)
            if p == Fraction(1, 2):
                assert total_variation(first, second) >= Fraction(3, 4)
    assert 4 * Fraction(1, 3)**2 < 1 < 4 * Fraction(1, 3)
    print("Labelled-tree enumeration and binomial survival agree with the exact census law.")


if __name__ == "__main__":
    main()
