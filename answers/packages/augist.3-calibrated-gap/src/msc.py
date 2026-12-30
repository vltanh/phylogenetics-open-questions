"""Exact sparse rational Kingman topology and bank-tail polynomials."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


def plus(target, terms, weight=1):
    for key, coefficient in terms.items():
        updated = target.get(key, 0) + coefficient * weight
        if updated:
            target[key] = updated
        else:
            target.pop(key, None)


def multiply(left, right):
    result = {}
    for a, u in left.items():
        for b, v in right.items():
            plus(result, {tuple(i + j for i, j in zip(a, b)): u * v})
    return result


def evaluate(terms, point):
    return sum(coefficient * prod(x ** k for x, k in zip(point, degree))
               for degree, coefficient in terms.items())


def rate(k):
    return k * (k - 1) // 2


def prescribed_mergers(k, ell, edge, dimension):
    """Probability polynomial for a specified ordered merger list, length k-ell."""
    terms = {}
    for j in range(ell, k + 1):
        degree = [0] * dimension
        degree[edge] = rate(j)
        denominator = prod(rate(h) - rate(j) for h in range(ell, k + 1) if h != j)
        terms[tuple(degree)] = Q(1, denominator)
    return terms


@cache
def first_leaf(tree):
    if isinstance(tree, int):
        return tree
    return min(map(first_leaf, tree))


def forest_order(forest):
    return tuple(sorted(forest, key=first_leaf))


@cache
def merger_counts(forest):
    """Counts of merger lists, grouped by the forest after all prescribed events."""
    counts = {forest: 1}
    active = counts
    while len(next(iter(active))) > 1:
        next_level = defaultdict(int)
        for state, count in active.items():
            for i, j in combinations(range(len(state)), 2):
                merged = (state[i], state[j])
                others = tuple(tree for h, tree in enumerate(state) if h not in (i, j))
                next_level[forest_order(others + (merged,))] += count
        counts.update(next_level)
        active = next_level
    return counts


def internal_branches(tree):
    if isinstance(tree, int):
        return ()
    left, right = tree
    return internal_branches(left) + internal_branches(right) + (tree,)


def topology_polynomials(species_tree):
    """One lineage per species. Edge coordinates are internal child-first order."""
    if isinstance(species_tree, int):
        return {species_tree: {(): Q(1)}}
    edges = internal_branches(species_tree)[:-1]
    dimension = len(edges)
    indices = {edge: j for j, edge in enumerate(edges)}
    unit = {(0,) * dimension: Q(1)}

    def entering(tree):
        left, right = tree
        return ((forest_order(a + b), multiply(u, v))
                for a, u in leaving(left).items()
                for b, v in leaving(right).items())

    @cache
    def leaving(tree):
        if isinstance(tree, int):
            return {(tree,): unit}
        exit_probabilities = defaultdict(dict)
        for forest, probability in entering(tree):
            for ends, count in merger_counts(forest).items():
                branch = prescribed_mergers(len(forest), len(ends), indices[tree], dimension)
                plus(exit_probabilities[ends], multiply(probability, branch), count)
        return exit_probabilities

    topologies = defaultdict(dict)
    for forest, probability in entering(species_tree):
        denominator = prod(rate(j) for j in range(2, len(forest) + 1))
        for ends, count in merger_counts(forest).items():
            if len(ends) == 1:
                plus(topologies[ends[0]], probability, Q(count, denominator))
    return dict(topologies)


def bank_tail(topologies, dimension, channels, statistic, observed):
    """Independent rational finite channels, all with the same edge coordinates."""
    if not channels or not topologies:
        raise ValueError("Provide nonempty channel and topology tables")
    if any(len(key) != dimension for table in topologies.values() for key in table):
        raise ValueError("Topology polynomial dimensions differ")
    unit = {(0,) * dimension: Q(1)}
    bank_laws = []
    for channel in channels:
        law = defaultdict(dict)
        for topology, polynomial in topologies.items():
            row = channel.get(topology, {})
            if (any(not isinstance(p, (Q, int)) for p in row.values())
                    or sum(row.values()) != 1 or min(row.values()) < 0):
                raise ValueError("Each channel row must be a probability distribution")
            for bank, probability in channel[topology].items():
                plus(law[bank], polynomial, probability)
        bank_laws.append(law)
    tail = {}
    for draw in product(*(law.items() for law in bank_laws)):
        banks, polynomials = zip(*draw)
        if statistic(banks) >= observed:
            joint = unit
            for polynomial in polynomials:
                joint = multiply(joint, polynomial)
            plus(tail, joint)
    return tail


def tail_upper_bound(polynomial, dimension, subdivisions):
    """Rational uniform upper bound on the polynomial's maximum on the cube."""
    if type(subdivisions) is not int or subdivisions < 1:
        raise ValueError("A positive number of subdivisions is required")
    axis = [Q(j, subdivisions) for j in range(subdivisions + 1)]
    grid_max = max(evaluate(polynomial, x) for x in product(axis, repeat=dimension))
    modulus = sum((abs(c) * sum(degree) for degree, c in polynomial.items()), Q(0))
    return min(Q(1), grid_max + modulus / (2 * subdivisions))
