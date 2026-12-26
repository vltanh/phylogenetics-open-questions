"""Return-cycle statistics for a sparse polynomial on observed pattern frequencies."""

from collections import Counter
from itertools import islice
from math import prod, sqrt


def return_cycles(observations, anchor):
    """Count half-open complete cycles after the first anchor, omitting the last partial cycle."""
    counts = None
    length = 0
    for state in observations:
        if state == anchor:
            if counts is not None:
                yield counts, length
            counts = Counter({anchor: 1})
            length = 1
        elif counts is not None:
            counts[state] += 1
            length += 1


def cycle_groups(observations, anchor, degree, terms):
    """Terms are (coefficient, word) pairs with word length at most degree."""
    if degree < 1:
        raise ValueError("degree must be positive")
    terms = tuple((coefficient, tuple(word)) for coefficient, word in terms)
    if any(len(word) > degree for _, word in terms):
        raise ValueError("monomial exceeds group degree")
    cycles = return_cycles(observations, anchor)
    while len(group := tuple(islice(cycles, degree))) == degree:
        lengths = [length for _, length in group]
        score = sum(coefficient *
                    prod(counts[state] for (counts, _), state in zip(group, word)) *
                    prod(lengths[len(word):])
                    for coefficient, word in terms)
        yield score, prod(lengths)


def analyze(observations, anchor, degree, terms, group_count):
    """Use exactly a predeclared number of complete groups, or return None."""
    if group_count < 2:
        raise ValueError("at least two groups are needed")
    count = 0
    total = squares = length_total = 0
    for score, length_product in islice(cycle_groups(observations, anchor, degree, terms), group_count):
        count += 1
        total += score
        squares += score * score
        length_total += length_product
    if count < group_count:
        return None
    mean = total / count
    variance = squares / count - mean * mean
    statistic = sqrt(count) * float(mean) / sqrt(variance) if variance > 0 else None
    return total / length_total, statistic
