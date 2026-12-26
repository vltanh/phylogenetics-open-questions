"""Check end-erosion subdivision and hidden-mark multiplicity with exact rationals."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial


def transition(length, remaining, survival):
    """Each of the remaining clocks runs at rate one, and a tick trims the right end."""
    if remaining > length:
        return Fraction(0)
    return comb(length, remaining) * survival**remaining * (1 - survival)**(
        length - remaining
    )


def occupation(length, remaining, survival):
    """Return the constant and elapsed-time coefficients of the integrated row entry."""
    if remaining > length:
        return Fraction(0), Fraction(0)
    constant = Fraction(0)
    for j in range(length - remaining + 1):
        power = j + remaining
        if power:
            constant += (
                comb(length, remaining)
                * comb(length - remaining, j)
                * (-1) ** j
                * (1 - survival**power)
                / power
            )
    return constant, Fraction(remaining == 0)


def verify_subdivision():
    cases = (Fraction(1), Fraction(2, 3), Fraction(1, 5))
    for p, q in product(cases, repeat=2):
        for length in range(5):
            states = range(length + 1)
            assert sum(transition(length, k, p) for k in states) == 1
            for k in states:
                assert transition(length, k, p * q) == sum(
                    transition(length, j, p) * transition(j, k, q) for j in states
                )
                direct_const, direct_time = occupation(length, k, p * q)
                final_const, final_time = occupation(length, k, q)
                early = [occupation(length, j, p) for j in states]
                assert direct_const == final_const + sum(
                    early[j][0] * transition(j, k, q) for j in states
                )
                assert direct_time == final_time == sum(
                    early[j][1] * transition(j, k, q) for j in states
                )


def verify_hidden_interleavings():
    # Positions distinguish hidden events, even where adjacent visible words agree.
    hidden = Fraction(2, 7)
    visible = ("a", "b")
    weights = {"a": Fraction(5, 9), "b": Fraction(3, 8)}
    for k in range(7):
        for observed in product(visible, repeat=k):
            for j in range(5):
                total = Fraction(0)
                for positions in combinations(range(k + j), j):
                    events = iter(observed)
                    mass = Fraction(1, factorial(k + j))
                    for i in range(k + j):
                        mass *= hidden if i in positions else weights[next(events)]
                    total += mass
                collapsed = hidden**j / (factorial(j) * factorial(k))
                for event in observed:
                    collapsed *= weights[event]
                assert total == collapsed


if __name__ == "__main__":
    verify_subdivision()
    verify_hidden_interleavings()
    print("End-erosion subdivision and ordered hidden-mark weights passed exact checks.")
