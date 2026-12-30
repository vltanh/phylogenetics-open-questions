"""Exact small time-jet checks for the marked branch law and Fourier alias."""

from collections import defaultdict
from fractions import Fraction
from math import factorial


ORDER = 4
MU = Fraction(5, 7)
BATCH_RATES = {1: Fraction(1, 3), 3: Fraction(2, 5), 4: Fraction(1, 11)}
TOTAL = sum(BATCH_RATES.values())
ONE = {(0, 0): Fraction(1)}
Z = {(0, 1): Fraction(1)}


def combine(*series):
    out = defaultdict(Fraction)
    for terms, scale in series:
        for index, value in terms.items():
            out[index] += value * scale
    return {index: value for index, value in out.items() if value}


def product(left, right):
    out = defaultdict(Fraction)
    for (t, k), a in left.items():
        for (s, m), b in right.items():
            if t + s <= ORDER:
                out[t + s, k + m] += a * b
    return {index: value for index, value in out.items() if value}


def integrate_next(terms, degree):
    return {(t + 1, k): value / (t + 1) for (t, k), value in terms.items() if t == degree}


def from_flow(active_rates):
    flow = Z.copy()
    immigration = ONE.copy()
    for order in range(ORDER):
        highest_size = max(active_rates, default=0)
        powers = [ONE]
        for _ in range(highest_size):
            powers.append(product(powers[-1], flow))
        births = combine((ONE, -TOTAL), *((powers[k], rate) for k, rate in active_rates.items()))
        velocity = combine((ONE, MU), (flow, -MU), (product(flow, births), 1))
        flow.update(integrate_next(velocity, order))
        immigration.update(integrate_next(product(immigration, births), order))

    immortal = product(Z, immigration)
    no_death = {(k, 0): (-MU) ** k / factorial(k) for k in range(ORDER + 1)}
    surviving = product(immortal, no_death)
    dead = combine((flow, 1), (surviving, -1))
    return immortal, surviving, dead


def from_generator(active_rates, immortal):
    weights = {(0, False) if immortal else (1, True): Fraction(1)}
    surviving = defaultdict(Fraction)
    dead = defaultdict(Fraction)
    for degree in range(ORDER + 1):
        updated = defaultdict(Fraction)
        for (length, has_founder), weight in weights.items():
            target = surviving if (immortal or has_founder) else dead
            target[degree, length + int(immortal)] += weight / factorial(degree)
            # The full birth rate also counts rejected sizes in the killed-prefix model.
            slots = length + int(immortal)
            updated[length, has_founder] -= weight * (MU * length + TOTAL * slots)
            for size, rate in active_rates.items():
                updated[length + size, has_founder] += weight * rate * slots
            if length > 0:
                updated[length - 1, has_founder] += weight * MU * (length - has_founder)
                if has_founder:
                    updated[length - 1, False] += weight * MU
        weights = {state: value for state, value in updated.items() if value}
    return dict(surviving), dict(dead)


def check_two_node_alias():
    coefficients = [Fraction(1, 12), Fraction(1, 4), Fraction(1, 6), Fraction(1, 3)]
    radius = Fraction(2, 3)
    samples = [sum(p * x**i for i, p in enumerate(coefficients)) for x in (radius, -radius)]
    for k in (0, 1):
        recovered = sum(p * (-1) ** (i * k) for i, p in enumerate(samples)) / (2 * radius**k)
        assert recovered - coefficients[k] == coefficients[k + 2] * radius**2
        assert 0 < recovered - coefficients[k] <= radius**2


def main():
    for prefix in range(5):
        rates = {size: rate for size, rate in BATCH_RATES.items() if size <= prefix}
        immortal, surviving, dead = from_flow(rates)
        assert from_generator(rates, True) == (immortal, {})
        assert from_generator(rates, False) == (surviving, dead)
    check_two_node_alias()
    print(f"All three marked laws match the direct generator through order {ORDER}.")
    print("Checked five prefixes with the total rate preserved and exact Fourier aliasing.")


if __name__ == "__main__":
    main()
