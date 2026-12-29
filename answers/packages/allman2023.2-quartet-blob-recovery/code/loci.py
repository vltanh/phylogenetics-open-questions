"""Locus bounds for quartet-support recovery from independent displayed trees."""
from argparse import ArgumentParser
from fractions import Fraction
import json


def first_below(base, cutoff):
    """Find the least nonnegative exponent with base**exponent <= cutoff."""
    if cutoff >= 1:
        return 0
    low, high = 0, 1
    while base**high > cutoff:
        low, high = high, 2 * high
    while low + 1 < high:
        mid = (low + high) // 2
        if base**mid <= cutoff:
            high = mid
        else:
            low = mid
    return high


def bounds(n, delta, alpha):
    """Use exact rational powers in the displayed-tree upper and lower tests."""
    if not isinstance(delta, Fraction) or not isinstance(alpha, Fraction):
        raise TypeError("use rational probabilities")
    if type(n) is not int or n < 5 or not 0 < delta <= Fraction(1, 3) or not 0 < alpha <= Fraction(1, 2):
        raise ValueError("need n >= 5, 0 < delta <= 1/3 and 0 < alpha <= 1/2")
    q = (n - 3) // 2
    upper = first_below(1 - delta, alpha / (8 * n))
    lower = first_below(1 - delta, 2 * alpha / (q * (1 - alpha)))
    return {"necessary_at_least": lower, "sufficient_at_most": upper}


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="number of attachment taxa")
    parser.add_argument("delta", type=Fraction, help="lower bound on every positive quartet probability")
    parser.add_argument("alpha", type=Fraction, help="maximum allowed error probability")
    args = parser.parse_args()
    try:
        print(json.dumps(bounds(args.n, args.delta, args.alpha), sort_keys=True))
    except ValueError as exc:
        parser.error(str(exc))
