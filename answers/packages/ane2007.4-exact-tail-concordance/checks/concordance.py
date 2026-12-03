"""Exact conditional draws in the uniform-base finite-topology concordance model."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction
from math import lcm, prod


class Complement:
    """Uniformly index all ranks outside a finite excluded set."""

    def __init__(self, size, excluded):
        excluded = sorted(set(excluded))
        if size < 1 or any(x < 0 or x >= size for x in excluded):
            raise ValueError("excluded rank outside the topology space")
        self.size = size - len(excluded)
        self.shifted = tuple(x - j for j, x in enumerate(excluded))

    def rank(self, index):
        if not 0 <= index < self.size:
            raise ValueError("complement index outside its range")
        return index + bisect_right(self.shifted, index)


def weighted_draw(weighted, rng):
    """A finite draw with exact rational probabilities using discrete randomness."""
    weighted = [(value, Fraction(w)) for value, w in weighted]
    if not weighted or any(w < 0 for _, w in weighted) or not any(w for _, w in weighted):
        raise ValueError("weights must be nonnegative with positive total")
    denominator = lcm(*(weight.denominator for _, weight in weighted))
    target = rng.randrange(sum(int(weight * denominator) for _, weight in weighted))
    for value, weight in weighted:
        target -= int(weight * denominator)
        if target < 0:
            return value
    raise AssertionError("integer draw outside its total weight")


def topology_count(taxa):
    if taxa < 3:
        raise ValueError("need at least three taxa")
    return prod(2*k-3 for k in range(3, taxa))


def insertion_history(taxa, rank):
    if not 0 <= rank < topology_count(taxa):
        raise ValueError("rank outside the topology space")
    digits = []
    for k in reversed(range(3, taxa)):
        rank, edge = divmod(rank, 2*k-3)
        digits.append(edge)
    return tuple(reversed(digits))


def conditional_draw(size, alpha, other_topologies, likelihood, candidates, bound, rng):
    """Draw without hard cutoff. The bound must hold for all unscored topologies.

    The topology prior is uniform on ranks 0 through size-1. The likelihood
    callback can cache values for a fixed locus and fixed shared parameters.
    Returns the sampled topology rank and the number of calls in the tail.
    """
    alpha, bound = Fraction(alpha), Fraction(bound)
    if alpha <= 0 or bound < 0:
        raise ValueError("concentration must be positive and tail bound nonnegative")
    occupancy = Counter(other_topologies)
    known = sorted(set(candidates) | occupancy.keys())
    tail = Complement(size, known)
    base_mass = alpha / size
    weighted = [(t, (base_mass + occupancy[t]) * Fraction(likelihood(t))) for t in known]
    if any(weight < 0 for _, weight in weighted):
        raise ValueError("likelihood weights cannot be negative")
    weighted.append((None, base_mass * bound * tail.size))
    calls = 0
    while True:
        t = weighted_draw(weighted, rng)
        if t is not None:
            return t, calls
        t = tail.rank(rng.randrange(tail.size))
        value = Fraction(likelihood(t))
        if not 0 <= value <= bound:
            raise ValueError("the likelihood is outside the stated tail bound")
        calls += 1
        if rng.randrange((value / bound).denominator) < (value / bound).numerator:
            return t, calls


def occupancy_prior_weight(size, alpha, assignment):
    """Unnormalized Dirichlet-multinomial mass for a labelled gene-to-tree map."""
    alpha = Fraction(alpha)
    return prod(prod(alpha / size + k for k in range(count))
                for count in Counter(assignment).values())
