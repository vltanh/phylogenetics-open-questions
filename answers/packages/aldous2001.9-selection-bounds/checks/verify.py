"""Exact finite reference probabilities and independent mathematical replay."""
from argparse import ArgumentParser
from collections import defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import product
import json
from pathlib import Path


def reference_mass(n, ratio):
    """PMF of the folded conditional split at a rational continuation ratio."""
    weights = defaultdict(Fraction)
    for i in range(1, n):
        weights[abs(2 * i - n)] += ratio ** (i - 1)
    total = sum(weights.values())
    return {d: weight / total for d, weight in weights.items()}


def sum_mass(masses):
    """Convolve PMFs supported on nonnegative integers."""
    current = {0: Fraction(1)}
    for mass in masses:
        updated = defaultdict(Fraction)
        for previous, left_weight in current.items():
            for next_value, right_weight in mass.items():
                updated[previous + next_value] += left_weight * right_weight
        current = updated
    return current


def reference_tail(totals, ratio, score):
    masses = (reference_mass(n, ratio) for n in totals)
    return sum(weight for d, weight in sum_mass(masses).items() if d >= score)


def lower_endpoint(totals, score, alpha, tolerance):
    """Return a rational bracket for the confidence lower endpoint."""
    lower = Fraction(1)
    upper = Fraction(2)
    if reference_tail(totals, lower, score) > alpha:
        return lower, lower
    while reference_tail(totals, upper, score) <= alpha:
        lower = upper
        upper *= 2
    while upper - lower > tolerance:
        middle = (lower + upper) / 2
        if reference_tail(totals, middle, score) <= alpha:
            lower = middle
        else:
            upper = middle
    return lower, upper


def direct_geometric_fold(n, q1, q2):
    """Obtain the conditional law by enumerating positive-geometric counts."""
    weights = defaultdict(Fraction)
    for i, j in product(range(1, n), repeat=2):
        if i + j == n:
            weights[abs(i - j)] += (1 - q1) * (1 - q2) * q1 ** (i - 1) * q2 ** (j - 1)
    total = sum(weights.values())
    return {d: value / total for d, value in weights.items()}


def check_laws():
    q_values = [Fraction(1, 10), Fraction(1, 5), Fraction(2, 3), Fraction(5, 6)]
    ratios = [Fraction(1), Fraction(23, 20), Fraction(3, 2), Fraction(2), Fraction(4)]
    laws = tail_comparisons = 0
    for n in range(2, 31):
        for q1, q2 in product(q_values, repeat=2):
            assert direct_geometric_fold(n, q1, q2) == reference_mass(n, max(q1, q2) / min(q1, q2))
            laws += 1
        for low, high in zip(ratios, ratios[1:]):
            left, right = reference_mass(n, low), reference_mass(n, high)
            for cutoff in range(n):
                p = sum(v for d, v in left.items() if d >= cutoff)
                q = sum(v for d, v in right.items() if d >= cutoff)
                assert p <= q
                tail_comparisons += 1
            if n >= 4:
                assert left[n - 2] < right[n - 2]
            else:
                assert set(left.values()) == {1}
    return laws, tail_comparisons


def check_convolution():
    comparisons = 0
    for totals in [(2, 3), (4, 7), (5, 9, 11), (4, 6, 8, 10)]:
        for high in [Fraction(1), Fraction(5, 4), Fraction(2)]:
            actual = [Fraction(1), (high + 1) / 2, high, Fraction(1)]
            reference = [reference_mass(n, high) for n in totals]
            result = sum_mass(reference)
            direct = defaultdict(Fraction)
            normalization = 0
            for allocation in product(*(range(1, n) for n in totals)):
                weight = high ** (sum(allocation) - len(totals))
                score = sum(abs(2 * i - n) for i, n in zip(allocation, totals))
                direct[score] += weight
                normalization += weight
            assert {score: weight / normalization for score, weight in direct.items()} == result
            truth = sum_mass([reference_mass(n, ratio) for n, ratio in zip(totals, actual)])
            for alpha in [Fraction(1, 20), Fraction(1, 10), Fraction(1, 4), Fraction(1, 2)]:
                rejected = sum(weight for s, weight in truth.items()
                               if reference_tail(totals, high, s) <= alpha)
                assert rejected <= alpha
                comparisons += 1
    return comparisons


def q_const(age, birth, death):
    net = birth - death
    if net == 0:
        return birth * age / (1 + birth * age)
    inverse_growth = (-net * age).exp()
    return birth * (1 - inverse_growth) / (birth - death * inverse_growth)


def check_rate_bound():
    comparisons = neutral_laws = 0
    with localcontext() as context:
        context.prec = 65
        rates = list(map(Decimal, ["0.01", "0.1", "0.5", "1", "2", "4"]))
        for age, death in product(map(Decimal, ["0.25", "1", "3"]), [Decimal(0)] + rates):
            for lower, upper in zip(rates, rates[1:]):
                q_low, q_high = q_const(age, lower, death), q_const(age, upper, death)
                assert 1 < q_high / q_low < upper / lower
                comparisons += 1
        for age in map(Fraction, [1, 2, "3/7"]):
            for q in map(Fraction, ["1/8", "1/2", "5/6", "99/100"]):
                gamma = q / (age * (1 - q))
                assert gamma * age / (1 + gamma * age) == q
                neutral_laws += 1
    return comparisons, neutral_laws


def check_thinning():
    trials = 0
    for growth, p, z in product(map(Fraction, [2, 3, 5]),
                                map(Fraction, ["1/16", "1/3", "1/2", 1]),
                                map(Fraction, [0, "1/5", "2/3", 1])):
        old_q = 1 - 1 / growth

        def geometric_pgf(value):
            return (1 - old_q) * value / (1 - old_q * value)

        extinct = geometric_pgf(1 - p)
        new_q = p * (growth - 1) / (1 + p * (growth - 1))
        centered = (geometric_pgf(1 - p + p * z) - extinct) / (1 - extinct)
        assert centered == (1 - new_q) * z / (1 - new_q * z)
        trials += 1
    for numerator, denominator in [(2, 1), (11, 10), (101, 100)]:
        roots = []
        for scale in range(1, 10):
            fast_growth = 2 ** (numerator * scale)
            slow_growth = 2 ** (denominator * scale)
            p = Fraction(1, fast_growth)
            fast_mass = p * (fast_growth - 1)
            slow_mass = p * (slow_growth - 1)
            roots.append((fast_mass / (1 + fast_mass)) / (slow_mass / (1 + slow_mass)))
        assert roots[-1] > 100
    return trials


def check():
    laws, tails = check_laws()
    errors = check_convolution()
    bounds, neutral = check_rate_bound()
    thinning = check_thinning()
    small, large = Fraction(23, 20), Fraction(29, 25)
    left = reference_tail([60, 60], small, 114)
    right = reference_tail([60, 60], large, 114)
    assert left < Fraction(1, 20) < right
    assert reference_tail([60, 60], Fraction(1), 114) == Fraction(12, 3481)
    lo, hi = lower_endpoint([60, 60], 114, Fraction(1, 20), Fraction(1, 10**6))
    assert small < lo < hi < large
    return {
        "ordered_geometric_law_checks": laws,
        "folded_tail_order_checks": tails,
        "convolution_and_error_checks": errors,
        "constant_rate_bound_decimal_checks": bounds,
        "locally_critical_matching_checks": neutral,
        "thinning_pgf_checks": thinning,
        "example": {
            "neutral_tail": "12/3481",
            "tail_at_1.15": float(left),
            "tail_at_1.16": float(right),
            "lower_endpoint_bracket": [float(lo), float(hi)],
        },
    }


def parse_pair(text):
    left, right = map(int, text.split(":"))
    if min(left, right) < 1:
        raise ValueError("both prespecified daughter clades must have a positive count")
    return left, right


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", type=parse_pair, help="daughter counts LEFT:RIGHT")
    parser.add_argument("--ratio", type=Fraction, default=Fraction(1), help="upper ratio in the null")
    parser.add_argument("--alpha", type=Fraction, default=Fraction(1, 20))
    parser.add_argument("--tolerance", type=Fraction, default=Fraction(1, 10**6))
    parser.add_argument("--verify", action="store_true", help="run all checks and compare saved results")
    args = parser.parse_args()
    if args.pairs:
        if args.ratio < 1 or not 0 < args.alpha < 1 or args.tolerance <= 0:
            parser.error("require ratio >= 1, 0 < alpha < 1, and tolerance > 0")
        totals = [left + right for left, right in args.pairs]
        score = sum(abs(left - right) for left, right in args.pairs)
        tail = reference_tail(totals, args.ratio, score)
        lo, hi = lower_endpoint(totals, score, args.alpha, args.tolerance)
        print(json.dumps({
            "conditional_tail_exact": str(tail),
            "conditional_tail": float(tail),
            "lower_endpoint_exact_bracket": list(map(str, [lo, hi])),
            "lower_endpoint_bracket": list(map(float, [lo, hi])),
        }, indent=2))
    elif args.verify:
        result = check()
        expected = json.loads(Path(__file__).with_name("results.json").read_text())
        assert result == expected
        print(json.dumps(result, indent=2))
    else:
        parser.error("supply at least one daughter pair or --verify")


if __name__ == "__main__":
    main()
