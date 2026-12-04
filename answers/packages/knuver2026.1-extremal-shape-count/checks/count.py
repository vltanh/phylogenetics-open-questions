"""Direct formula and dyadic-neighbourhood formulas for extremal shape counts."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations
from math import comb


def is_power_of_two(n):
    return n > 0 and n & (n - 1) == 0


@cache
def max_smaller_sum(n):
    """Maximum Nb, calculated by counting set bits in [0,n)."""
    total = 0
    for j in range(n.bit_length()):
        half_period = 1 << j
        periods, tail = divmod(n, 2 * half_period)
        total += periods * half_period + max(0, tail - half_period)
    return total


@cache
def splits(n):
    optimum = max_smaller_sum(n)
    return tuple(
        (n - b, b) for b in range(1, n // 2 + 1)
        if max_smaller_sum(n - b) + max_smaller_sum(b) + b == optimum
    )


@cache
def rule_weights(s):
    rules = defaultdict(Fraction)
    for a, b in splits(s):
        children = tuple(t for t in (a, b) if not is_power_of_two(t))
        if a > b:
            rules[children] += 1
        else:
            rules[children] += Fraction(1, 2)
            rules[children[:1]] += Fraction(1, 2)
    return tuple(rules.items())


def weak_compositions(total, parts):
    """Multiplicity vectors with given total, by stars and bars."""
    end = total + parts - 1
    for bars in combinations(range(end), parts - 1):
        yield tuple(right - left - 1 for left, right in zip((-1,) + bars, bars + (end,)))


@cache
def expansions(s, count):
    rules = rule_weights(s)
    result = defaultdict(Fraction)
    for multiplicities in weak_compositions(count, len(rules)):
        remaining, weight = count, Fraction(1)
        children = defaultdict(int)
        for ((child_sizes, rule_weight), times) in zip(rules, multiplicities, strict=True):
            weight *= comb(remaining, times) * rule_weight**times
            remaining -= times
            for size in child_sizes:
                children[size] += times
        output = tuple(sorted((size, qty) for size, qty in children.items() if qty))
        result[output] += weight
    return tuple(result.items())


def direct_count(n):
    """Extract the constant term by contracting one size at a time."""
    if n < 1:
        raise ValueError("A rooted tree needs a positive number of leaves")
    if is_power_of_two(n):
        return 1
    profiles = {((n, 1),): Fraction(1)}
    for s in range(n, 1, -1):
        next_profiles = defaultdict(Fraction)
        for profile, contribution in profiles.items():
            remaining = dict(profile)
            count = remaining.pop(s, 0)
            if count == 0:
                next_profiles[profile] += contribution
                continue
            assert count <= n // s
            for children, weight in expansions(s, count):
                joined = remaining.copy()
                for size, qty in children:
                    joined[size] = joined.get(size, 0) + qty
                next_profiles[tuple(sorted(joined.items()))] += weight * contribution
        profiles = next_profiles
    assert set(profiles) == {()}
    result = profiles[()]
    assert result.denominator == 1
    return result.numerator


def unordered_pair_count(a, b, counts):
    return counts[a] * counts[b] if a > b else comb(counts[a] + 1, 2)


def counts_through(n):
    """Corollary 2, used for comparisons and the small dyadic seed values."""
    values = [0, 1]
    for s in range(2, n + 1):
        values.append(sum(unordered_pair_count(a, b, values) for a, b in splits(s)))
    return values


def newton_coefficients(samples):
    coefficients = []
    while samples:
        coefficients.append(samples[0])
        samples = [right - left for left, right in zip(samples, samples[1:])]
    return coefficients


def evaluate(coefficients, index):
    value, binomial = 0, 1
    for degree, coefficient in enumerate(coefficients):
        value += coefficient * binomial
        binomial = binomial * (index - degree) // (degree + 1)
    return value


def dyadic_polynomial(offset, side):
    """Return k0 and coefficients in the basis binomial(k-k0, j)."""
    if offset < 1 or side not in (-1, 1):
        raise ValueError("Use a positive offset and side +1 or -1")
    base = offset.bit_length() if side == 1 else 1 + (offset - 1).bit_length()
    power = 1 << base
    seeds = counts_through(power + offset if side == 1 else max(power, offset))
    polys = [[1]]
    for s in range(1, offset + 1):
        degree = 2 * s - 1 if side == 1 else s - 1
        increments = []
        for step in range(degree):
            values = [evaluate(polys[t], step) for t in range(s)]
            difference = sum(unordered_pair_count(a, b, values) for a, b in splits(s))
            if side == 1:
                difference += seeds[s]
            increments.append(difference)
        samples = list(accumulate(increments, initial=seeds[power + side * s]))
        coefficients = newton_coefficients(samples)
        assert coefficients[-1] > 0
        polys.append(coefficients)
    return base, polys[-1]


def main():
    parser = ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    direct = modes.add_parser("direct")
    direct.add_argument("leaves", type=int)
    dyadic = modes.add_parser("dyadic")
    dyadic.add_argument("side", type=int, choices=(-1, 1))
    dyadic.add_argument("offset", type=int)
    dyadic.add_argument("exponent", type=int)
    args = parser.parse_args()
    if args.mode == "direct":
        print(direct_count(args.leaves))
    else:
        base, coefficients = dyadic_polynomial(args.offset, args.side)
        if args.exponent < base:
            parser.error(f"the dyadic formula starts at exponent {base}")
        print(evaluate(coefficients, args.exponent - base))


if __name__ == "__main__":
    main()
