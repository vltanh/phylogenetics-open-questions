"""Max-profile recurrences for a supplied finite transition table."""

from bisect import bisect_left
from fractions import Fraction
from itertools import product


def combine_profiles(children, transitions, state_count, compress=lambda value: value):
    """One operation after fixing the local support marking.

    A transition is (compatible child states, parent state, new witness weight).
    None denotes an unattainable state. Each finite weight is nonnegative.
    """
    parent = [None] * state_count
    for inputs, target, increment in transitions:
        values = [profile[state] for profile, state in zip(children, inputs, strict=True)]
        if any(value is None for value in values):
            continue
        count = sum(values) + increment
        if parent[target] is None or count > parent[target]:
            parent[target] = count
    return tuple(None if value is None else compress(value) for value in parent)


def support_profiles(child_tables, local_choices, state_count, compress=lambda value: value):
    """Enumerate all support-choice profiles and keep one derivation per profile.

    An application with live boundary marks keeps separate child tables for
    compatible support-bit keys and supplies the corresponding transitions.
    """
    results = {}
    for child_keys in product(*(table.keys() for table in child_tables)):
        for local_choice, transitions in local_choices.items():
            profile = combine_profiles(child_keys, transitions, state_count, compress)
            results.setdefault(profile, (local_choice, child_keys))
    return results


def upward_rounding(vertex_count, depth, tolerance):
    """An exact rational bucketing map for the rounded profile recurrence."""
    epsilon = Fraction(tolerance)
    if vertex_count < 1 or depth < 1 or not 0 < epsilon <= 1:
        raise ValueError("expected positive vertex count, depth, and tolerance at most one")
    factor = 1 + epsilon / (2 * depth)
    buckets = [Fraction(1)]
    while buckets[-1] < (1 + epsilon) * vertex_count:
        buckets.append(buckets[-1] * factor)

    def round_positive(value):
        if not value:
            return value
        index = bisect_left(buckets, value)
        if index == len(buckets):
            raise ValueError("count exceeds the stated vertex bound")
        return buckets[index]

    return round_positive
