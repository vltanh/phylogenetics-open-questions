"""Exact B1 mean, variance and root reciprocal-height expectation by leaf count."""
from fractions import Fraction
from math import lcm
from typing import NamedTuple


class Moments(NamedTuple):
    mean: Fraction
    variance: Fraction
    root_toll: Fraction


def moment_table(limit: int, model: str) -> dict[int, Moments]:
    if limit < 1 or model not in {"yule", "pda"}:
        raise ValueError("use a positive leaf limit and the yule or pda model")
    scale = lcm(*range(1, limit))
    # Unnormalized triples hold count, first and second moments on the scale.
    zero = (0, 0, 0)
    incl = [zero] * (limit + 1)
    incl[1] = (1, 0, 0)
    excl = incl.copy()
    root_sum = [0] * (limit + 1)
    for height in range(1, limit):
        old = incl.copy()
        toll = scale // height
        for n in range(height + 1, limit + 1):
            count = first = second = 0
            interleaves = 1
            for k in range(1, n):
                a, b, c = old[k]
                d, e, f = old[n - k]
                count += interleaves * a * d
                first += interleaves * (a * e + b * d)
                second += interleaves * (a * f + c * d + 2 * b * e)
                if model == "yule" and k < n - 1:
                    interleaves = interleaves * (n - 1 - k) // k
            old_count, old_first, old_second = excl[n]
            dc, df, ds = count - old_count, first - old_first, second - old_second
            _, prior_first, prior_second = old[n]
            incl[n] = (count, prior_first + df + toll * dc,
                       prior_second + ds + 2 * toll * df + toll**2 * dc)
            excl[n] = count, first, second
            root_sum[n] += toll * dc
    result = {}
    for n in range(1, limit + 1):
        count, first, second = excl[n]
        mean = Fraction(first, count * scale)
        result[n] = Moments(mean, Fraction(second, count * scale**2) - mean**2,
                            Fraction(root_sum[n], count * scale))
    return result


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", choices=["yule", "pda"])
    parser.add_argument("leaves", type=int)
    args = parser.parse_args()
    print(moment_table(args.leaves, args.model)[args.leaves])
