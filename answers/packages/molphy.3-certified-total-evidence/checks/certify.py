"""Exact rational likelihood enclosures for a finite list of scored trees."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import permutations, product


@dataclass(frozen=True)
class Fork:
    """An internal node and its two directed edges (Poisson mean, child)."""

    edges: tuple


def reverse_segment(state, left, right):
    return state[:left] + tuple(-v for v in reversed(state[left:right])) + state[right:]


def signed_states(marker_count):
    if marker_count < 1:
        raise ValueError("At least one mobile marker is required")
    return tuple(
        tuple(gene * sign for gene, sign in zip(order, signs))
        for order in permutations(range(1, marker_count + 1))
        for signs in product((1, -1), repeat=marker_count)
    )


def reversal_neighbors(states):
    lookup = {state: index for index, state in enumerate(states)}
    marker_count = len(states[0])
    segments = [(i, j) for i in range(marker_count) for j in range(i + 1, marker_count + 1)]
    return tuple(
        tuple(lookup[reverse_segment(state, i, j)] for i, j in segments)
        for state in states
    )


def row_average(neighbors, vector):
    return tuple(
        sum(vector[j] for j in targets) / len(targets)
        for targets in neighbors
    )


def edge_lower_and_message(mean, cap, neighbors, message):
    """Return the accepted-count mass lower bound and a conditional message."""
    mean = Fraction(mean)
    if mean < 0 or cap < 0 or mean >= cap + 2:
        raise ValueError("Require mean >= 0, cap >= 0, and mean < cap + 2")
    weight = total = Fraction(1)
    weighted = message
    for k in range(1, cap + 1):
        weight *= mean / k
        total += weight
        message = row_average(neighbors, message)
        weighted = tuple(x + weight * y for x, y in zip(weighted, message))
    next_weight = weight * mean / (cap + 1)
    ratio = mean / (cap + 2)
    tail_upper = next_weight / (1 - ratio)
    lower = total / (total + tail_upper)
    return lower, tuple(x / total for x in weighted)


def order_interval(tree, observed, states, neighbors, cap, prior=None):
    """Enclose the truncated inversion likelihood with a common cutoff cap."""
    if prior is None:
        prior = (Fraction(1, len(states)),) * len(states)
    else:
        prior = tuple(map(Fraction, prior))
    if len(prior) != len(states) or any(p < 0 for p in prior) or sum(prior) != 1:
        raise ValueError("The prior must be a normalized nonnegative vector")

    def visit(node):
        if isinstance(node, str):
            if observed[node] not in states:
                raise ValueError("Observed order does not belong to the state space")
            return Fraction(1), tuple(Fraction(state == observed[node]) for state in states)
        a = Fraction(1)
        likelihoods = (Fraction(1),) * len(states)
        for mean, child in node.edges:
            child_a, child_message = visit(child)
            edge_a, edge_message = edge_lower_and_message(mean, cap, neighbors, child_message)
            a *= child_a * edge_a
            likelihoods = tuple(x * y for x, y in zip(likelihoods, edge_message))
        return a, likelihoods

    lower_mass, message = visit(tree)
    conditional = sum(p * x for p, x in zip(prior, message))
    return lower_mass * conditional, 1 - lower_mass * (1 - conditional)


def total_interval(sequence_interval, rearrangement_interval):
    s_lo, s_hi = map(Fraction, sequence_interval)
    if not 0 <= s_lo <= s_hi <= 1:
        raise ValueError("The sequence interval must enclose a probability in [0, 1]")
    r_lo, r_hi = rearrangement_interval
    return s_lo * r_lo, s_hi * r_hi


def certified_best(intervals):
    """Return a unique certified winner, or None when intervals overlap."""
    if not intervals:
        raise ValueError("At least one candidate is required")
    winner = max(intervals, key=lambda name: intervals[name][0])
    if all(intervals[winner][0] > hi for name, (_, hi) in intervals.items() if name != winner):
        return winner
    return None
