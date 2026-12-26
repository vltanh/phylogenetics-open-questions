"""Audit finite likelihoods on synthetic trees by direct state assignment."""

from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from solver import Tree, fit


def edge_mass(probability, left, right, states):
    return 1 - probability if left == right else probability / (states - 1)


def pattern_mass(tree, states, pattern):
    fixed = dict(zip(tree.leaf_vertices, pattern, strict=True))
    hidden = [vertex for vertex in range(tree.vertex_count) if vertex not in fixed]
    total = Fraction(0)
    for labels in product(range(states), repeat=len(hidden)):
        assignment = fixed | dict(zip(hidden, labels, strict=True))
        total += prod(
            edge_mass(p, assignment[u], assignment[v], states)
            for u, v, p in tree.edges
        )
    return total


def all_labelled_spanning_trees(size):
    for code in product(range(size), repeat=size - 2):
        remaining = [1 + code.count(i) for i in range(size)]
        edges = []
        for vertex in code:
            leaf = remaining.index(1)
            edges.append((leaf, vertex))
            remaining[leaf] -= 1
            remaining[vertex] -= 1
        edges.append(tuple(i for i, count in enumerate(remaining) if count == 1))
        yield edges


def fit_pair_mass(rows, states, counts, a, b):
    length = sum(counts)
    distance = sum(c for x, y, c in zip(rows[a], rows[b], counts, strict=True) if x != y)
    p = min(Fraction(distance, length), Fraction(states - 1, states))
    return (1 - p)**(length - distance) * (p / (states - 1))**distance


def check_against_trees(states, rows, counts, comparator):
    size = len(rows)
    output = fit(rows, states, counts)
    degrees = [0] * output.vertex_count
    for a, b, p in output.edges:
        assert 0 <= p <= Fraction(states - 1, states)
        degrees[a] += 1
        degrees[b] += 1
    assert all(degree == (1 if i in output.leaf_vertices else 3)
               for i, degree in enumerate(degrees))
    assert len(output.edges) == output.vertex_count - 1

    patterns = tuple(zip(*rows, strict=True))
    observed = prod(pattern_mass(output, states, pattern)**count
                    for pattern, count in zip(patterns, counts, strict=True))
    exact_pair = {(a, b): fit_pair_mass(rows, states, counts, a, b)
                  for a in range(size) for b in range(a + 1, size)}
    best_spanning = max(
        prod(exact_pair[tuple(sorted(edge))] for edge in edges)
        for edges in all_labelled_spanning_trees(size)
    )
    assert observed == best_spanning
    comparison = prod(pattern_mass(comparator, states, pattern)**count
                      for pattern, count in zip(patterns, counts, strict=True))
    assert observed**size >= comparison**(2 * (size - 1))


def check_samples():
    random = Random(4802)
    for states in (2, 3, 5):
        cutoff = Fraction(states - 1, states)
        for _ in range(12):
            pair = [0, 1, 2, 3, 4]
            random.shuffle(pair)
            a, b, c, d, e = pair
            shape = ((a, 5), (b, 5), (5, 6), (c, 6), (6, 7), (d, 7), (e, 7))
            options = (Fraction(0), Fraction(1, 9), Fraction(2, 7), cutoff)
            comparator = Tree(tuple(range(5)), 8, tuple(
                (i, j, random.choice(options)) for i, j in shape
            ))
            rows = tuple(tuple(random.randrange(states) for _ in range(7)) for _ in range(5))
            counts = (0, 1, 4, 7, 3, 11, 2)
            check_against_trees(states, rows, counts, comparator)

        # All observations disagree, so the edge is fitted at the symmetric cutoff.
        result = fit(((0, 0), (1, 1)), states, (1, 15))
        assert result.edges == ((0, 1, cutoff),)


def check_sharpness():
    size = 4
    length = 100
    rows = tuple(tuple(int(leaf == column) for column in range(length))
                 for leaf in range(size))
    p = Fraction(1, length)
    star = Tree(tuple(range(size)), size + 1, tuple((i, size, p) for i in range(size)))
    lifted_star = Tree((0, 1, 2, 3), 6,
                       ((0, 4, p), (1, 4, p), (2, 5, p), (3, 5, p), (4, 5, Fraction(0))))
    output = fit(rows)
    output_mass = Fraction(1)
    star_mass = Fraction(1)
    for pattern in zip(*rows, strict=True):
        probability = pattern_mass(star, 2, pattern)
        assert probability == pattern_mass(lifted_star, 2, pattern)
        star_mass *= probability
        output_mass *= pattern_mass(output, 2, pattern)
    assert output_mass == (
        (Fraction(2, length)**2 * (1 - Fraction(2, length))**(length - 2))**(size - 1)
    )
    assert (p * (1 - p)**(length - 1))**size <= star_mass
    assert output_mass**size >= star_mass**(2 * (size - 1))


if __name__ == "__main__":
    check_samples()
    check_sharpness()
    print("Exact spanning-tree optima, binary lifts and sum-over-states comparators passed.")
