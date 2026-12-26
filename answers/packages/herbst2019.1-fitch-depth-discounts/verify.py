"""Compare level-discount thresholds with literal Fitch messages and vertex histories."""
from fractions import Fraction
from itertools import product
from math import inf


def thresholds(weights):
    ambiguous = excluded = inf
    for weight in reversed(weights):
        old_ambiguous = ambiguous
        ambiguous = min(weight, excluded)
        excluded = ambiguous + min(weight, old_ambiguous)
    return ambiguous, excluded


def literal(weights, states):
    # (true root label, full Fitch output mask) -> least cost over assignments.
    row = {(a, 1 << a): 0 for a in range(states)}
    for weight in reversed(weights):
        new = {}
        for a in range(states):
            arrivals = {}
            for (child, mask), cost in row.items():
                price = cost + (weight if a != child else 0)
                arrivals[mask] = min(price, arrivals.get(mask, inf))
            for left, x in arrivals.items():
                for right, y in arrivals.items():
                    mask = (left & right) or (left | right)
                    new[a, mask] = min(new.get((a, mask), inf), x + y)
        row = new
    ambiguous = min((v for (a, mask), v in row.items() if mask != 1 << a), default=inf)
    excluded = min((v for (a, mask), v in row.items() if not mask & (1 << a)), default=inf)
    return ambiguous, excluded


def main():
    checks = 0
    for depth in range(1, 6):
        for weights in product((Fraction(0), Fraction(1, 3), Fraction(2)), repeat=depth):
            for states in (2, 3, 4):
                assert thresholds(weights) == literal(weights, states)
                checks += 1
    a, e = 1, 2
    for depth in range(1, 31):
        # A price larger than 2^d forbids every change above the last level
        # in an optimal history. An all-tip change costs at most 2^d.
        weights = [2**depth+1] * (depth-1) + [1]
        assert thresholds(weights) == (a, e)
        a, e = e, a+e
    print(f"{checks} finite schedules/alphabet pairs agree with literal Fitch optimization.")
    print("Exact ambiguity and exclusion counts agree with Fibonacci witnesses through depth 30.")


if __name__ == "__main__":
    main()
