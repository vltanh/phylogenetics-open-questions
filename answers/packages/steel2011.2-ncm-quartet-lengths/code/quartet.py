"""Four-state quartet scoring and exact finite example laws."""

from fractions import Fraction
from itertools import product
from math import prod

STATES = range(4)
PATTERNS = tuple(product(STATES, repeat=4))
SPLITS = (((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)))


def character(tag, state):
    return (-1) ** ((tag & state).bit_count() % 2)


def transition(fidelity, source, target):
    return (1 - fidelity) / 4 + fidelity * (source == target)


def jc_pattern(pattern, split, pendants, internal):
    (i, j), (k, l) = split
    return sum(
        transition(internal, u, v)
        * transition(pendants[i], u, pattern[i])
        * transition(pendants[j], u, pattern[j])
        * transition(pendants[k], v, pattern[k])
        * transition(pendants[l], v, pattern[l])
        / 4
        for u in STATES
        for v in STATES
    )


def jc_law(split, pendants, internal):
    return {pattern: jc_pattern(pattern, split, pendants, internal) for pattern in PATTERNS}


def mixed_law(split, low, high):
    internal = 4 * low * high / (low + high) ** 2
    components = []
    for choice in product((False, True), repeat=2):
        pendants = [None] * 4
        for (i, j), reversed_pair in zip(split, choice):
            pendants[i], pendants[j] = (high, low) if reversed_pair else (low, high)
        components.append(jc_law(split, pendants, internal))
    return {pattern: sum(component[pattern] for component in components) / 4 for pattern in PATTERNS}


def expected_character(tags, split, pendants, internal):
    a, b, c, d = tags
    if a ^ b ^ c ^ d:
        return Fraction(0)
    i, j = split[0]
    pendent_weight = prod(pendants[k] for k, tag in enumerate(tags) if tag)
    return pendent_weight * (internal if tags[i] ^ tags[j] else 1)


def infer_cm(sites):
    pairs = tuple(pair for split in SPLITS for pair in split)
    pair_sums = dict.fromkeys(pairs, 0)
    for site in sites:
        signs = [character(1, state) for state in site]
        for i, j in pairs:
            pair_sums[i, j] += signs[i] * signs[j]
    return max(SPLITS, key=lambda split: prod(pair_sums[pair] for pair in split))


def infer_ncm(sites):
    quadruple_sums = dict.fromkeys(SPLITS, 0)
    for site in sites:
        for split in SPLITS:
            (i, j), (k, l) = split
            quadruple_sums[split] += (
                character(1, site[i]) * character(1, site[j])
                * character(2, site[k]) * character(2, site[l])
            )
    return max(SPLITS, key=quadruple_sums.__getitem__)
