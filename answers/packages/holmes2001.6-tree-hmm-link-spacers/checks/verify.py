#!/usr/bin/env python3
"""Exact rational checks of scaffold, spacer and compression calculations."""

from fractions import Fraction as F
from functools import cache
from itertools import product

ALPHABET = ("a", "b")
RAILS = tuple(product((False, True), repeat=2))
CLASSES = ((F(1, 5), F(2, 5), F(3, 5)), (F(3, 5), F(4, 5), F(1, 3)))
INITIAL = (F(2, 5), F(3, 5))
TRANSITION = ((F(1, 4), F(3, 4)), (F(2, 3), F(1, 3)))


def mass(probability, state):
    return probability if state in (True, "a") else 1 - probability


def finite_step(probability, old, new, retention):
    return retention * (old == new) + (1 - retention) * mass(probability, new)


def leaf_joint(probability, states, evidence):
    return sum(
        mass(probability, root)
        * (finite_step(probability, root, evidence[0], F(1, 3)) if evidence[0] is not None else 1)
        * (finite_step(probability, root, evidence[1], F(2, 3)) if evidence[1] is not None else 1)
        for root in states
    )


@cache
def column(c, incoming, outgoing, emitted):
    if tuple(x is not None for x in emitted) != incoming:
        return F(0)
    match, delete, letter = CLASSES[c]
    bits = tuple(old != new for old, new in zip(incoming, outgoing))
    match_data = tuple(bit if rail else None for bit, rail in zip(bits, incoming))
    delete_data = tuple(bit if not rail else None for bit, rail in zip(bits, incoming))
    return (
        leaf_joint(match, (False, True), match_data)
        * leaf_joint(delete, (False, True), delete_data)
        * leaf_joint(letter, ALPHABET, emitted)
    )


def literal_column(c, incoming, outgoing, emitted):
    match, delete, letter = CLASSES[c]
    probabilities = (match, delete, letter)
    states = tuple(product((False, True), (False, True), ALPHABET))
    total = F(0)
    for root, left, right in product(states, repeat=3):
        observed_rails = tuple(old != triple[0 if old else 1] for old, triple in zip(incoming, (left, right)))
        observed_letters = tuple(triple[2] if old else None for old, triple in zip(incoming, (left, right)))
        if observed_rails != outgoing or observed_letters != emitted:
            continue
        weight = F(1)
        for probability, ancestor, x, y in zip(probabilities, root, left, right):
            weight *= (
                mass(probability, ancestor)
                * finite_step(probability, ancestor, x, F(1, 3))
                * finite_step(probability, ancestor, y, F(2, 3))
            )
        total += weight
    return total


@cache
def spacer(c, first, second):
    """Exact stationary two-tip TKF91 mass using the total path time."""
    rho = (F(1, 2), F(2, 3), F(1, 2))[c]
    survivor = (F(1, 4), F(1, 8), F(1, 4))[c]
    decay = F(1, 2)
    dead = (1 - decay) / (1 - rho * decay)
    beta = rho * dead
    probability = (CLASSES[0][2], CLASSES[1][2], F(1, 2))[c]

    def word_mass(word):
        value = F(1)
        for a in word:
            value *= mass(probability, a)
        return value

    @cache
    def blocks(old, new):
        if not old:
            return F(not new)
        value = dead * blocks(old[1:], new)
        for count in range(1, len(new) + 1):
            b = new[0]
            prefix = (1 - beta) * beta ** (count - 1) * word_mass(new[1:count])
            prefix *= (
                survivor * finite_step(probability, old[0], b, F(3, 7))
                + (1 - survivor - dead) * mass(probability, b)
            )
            value += prefix * blocks(old[1:], new[count:])
        return value

    return (1 - rho) * rho ** len(first) * word_mass(first) * sum(
        (1 - beta) * beta ** cut * word_mass(second[:cut]) * blocks(first, second[cut:])
        for cut in range(len(second) + 1)
    )


def prefixes(words, start):
    return product(*(range(a, len(w) + 1) for w, a in zip(words, start)))


def gap_mass(c, words, start, end):
    parts = [w[a:b] for w, a, b in zip(words, start, end)]
    return spacer(c, *parts)


def consume_site(words, place, rails):
    ends = tuple(a + emits for a, emits in zip(place, rails))
    if any(end > len(w) for w, end in zip(words, ends)):
        return None
    emitted = tuple(w[a] if emits else None for w, a, emits in zip(words, place, rails))
    return ends, emitted


def table(words, sites):
    full = tuple(map(len, words))

    @cache
    def visit(left, previous, incoming, prefix):
        total = F(0)
        for end in prefixes(words, prefix):
            weight = gap_mass(previous, words, prefix, end)
            if not left:
                total += weight * (end == full)
                continue
            observed = consume_site(words, end, incoming)
            if observed is None:
                continue
            successor, emitted = observed
            for c, outgoing in product(range(2), RAILS):
                choice = INITIAL[c] if previous == 2 else TRANSITION[previous][c]
                total += weight * choice * column(c, incoming, outgoing, emitted) * visit(
                    left - 1, c, outgoing, successor
                )
        return total

    return visit(sites, 2, (True, True), (0, 0))


def literal_splits(words, sites):
    full = tuple(map(len, words))
    total = F(0)
    for classes, rails in product(product(range(2), repeat=sites), product(RAILS, repeat=sites)):
        choice = INITIAL[classes[0]] if sites else F(1)
        for a, b in zip(classes, classes[1:]):
            choice *= TRANSITION[a][b]
        states = ((True, True), *rails)

        def expand(site, prefix):
            previous = classes[site - 1] if site else 2
            if site == sites:
                return gap_mass(previous, words, prefix, full)
            subtotal = F(0)
            for end in prefixes(words, prefix):
                observed = consume_site(words, end, states[site])
                if observed is None:
                    continue
                successor, emitted = observed
                subtotal += (
                    gap_mass(previous, words, prefix, end)
                    * column(classes[site], states[site], states[site + 1], emitted)
                    * expand(site + 1, successor)
                )
            return subtotal

        total += choice * expand(0, (0, 0))
    return total


def compression():
    """Two-site reversible finite fixture, with a silent second scaffold letter."""
    states = tuple(product((False, True), ALPHABET))
    observed = {x: "a" if x[0] else "a" + x[1] for x in states}
    words = tuple(sorted(set(observed.values())))
    stationary = {x: F(1, 4) for x in states}
    one = {
        (x, y): (F(3, 4) if x[0] == y[0] else F(1, 4)) * (x[1] == y[1])
        for x, y in product(states, repeat=2)
    }
    two = {(x, z): sum(one[x, y] * one[y, z] for y in states) for x, z in product(states, repeat=2)}

    def coarse(steps, x, z):
        marginal = sum(stationary[s] for s in states if observed[s] == x)
        return sum(
            stationary[s] * steps[s, t]
            for s, t in product(states, repeat=2)
            if observed[s] == x and observed[t] == z
        ) / marginal

    raw_aa = coarse(two, "aa", "aa")
    chained_aa = sum(coarse(one, "aa", y) * coarse(one, y, "aa") for y in words)
    norm = F(0)
    for x in states:
        g = sum(one[x, y] for y in states if observed[y] == "aa")
        norm += stationary[x] * (g - coarse(one, observed[x], "aa")) ** 2
    assert stationary[(False, "a")] * (raw_aa - chained_aa) == norm > 0
    return raw_aa - chained_aa


if __name__ == "__main__":
    factors = 0
    for c, incoming, outgoing, emitted in product(
        range(2), RAILS, RAILS, product((None, *ALPHABET), repeat=2)
    ):
        assert column(c, incoming, outgoing, emitted) == literal_column(c, incoming, outgoing, emitted)
        factors += 1
    likelihoods = 0
    for words, sites in product(product(("", "a", "b", "ab", "ba"), repeat=2), range(3)):
        assert table(words, sites) == literal_splits(words, sites)
        likelihoods += 1
    print(f"{factors} exact scaffold factors and {likelihoods} exact TKF91 spacer likelihood comparisons")
    print(f"Exact stationary compression gap in the two-site fixture: {compression()}")
