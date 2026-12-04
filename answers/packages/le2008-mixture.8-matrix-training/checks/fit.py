"""Rate-normalized mixture directions and fixed-bank two-matrix optimization."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations
from math import prod
from pathlib import Path
import json

from phylo import cover_error, leaves, matrix_grid, parse_tree, pattern_bounds, total_length


def mix(left, right, weight):
    return [weight * a + (1 - weight) * b for a, b in zip(left, right, strict=True)]


def product_likelihood(vector, counts):
    return prod(p ** n for p, n in zip(vector, counts, strict=True))


def balanced_pairs(rates):
    for i, j in combinations(range(len(rates)), 2):
        low, high = sorted((i, j), key=rates.__getitem__)
        if rates[low] < 1 < rates[high]:
            weight = (rates[high] - 1) / (rates[high] - rates[low])
            yield (low, high, weight)


def oracle(rates, scores):
    """Upper hull of (mean rate, directional score), evaluated at rate one."""
    by_rate = {}
    for i, (rate, score) in enumerate(zip(rates, scores, strict=True)):
        if rate not in by_rate or score > scores[by_rate[rate]]:
            by_rate[rate] = i

    def slope(i, j):
        return (scores[j] - scores[i]) / (rates[j] - rates[i])

    hull = []
    for _, index in sorted(by_rate.items()):
        while len(hull) >= 2 and slope(hull[-2], hull[-1]) <= slope(hull[-1], index):
            hull.pop()
        hull.append(index)
    for i in hull:
        if rates[i] == 1:
            return scores[i], (i,), (F(1),)
    for i, j in zip(hull, hull[1:]):
        if rates[i] < 1 < rates[j]:
            weight = (rates[j] - 1) / (rates[j] - rates[i])
            return weight * scores[i] + (1 - weight) * scores[j], (i, j), (weight, 1 - weight)
    raise ValueError("bank has no rate-one mixture")


def profile_segment(left, right, counts, iterations):
    """Lower, upper and feasible weight on left for a unit-rate pair."""
    if any(a == b == 0 for a, b in zip(left, right, strict=True)):
        return F(0), F(0), F(1, 2)

    def slope(weight):
        probabilities = mix(left, right, weight)
        if 0 in probabilities:
            # Every zero endpoint has an inward positive probability.
            return 1 if weight == 0 else -1
        return sum(n * (a - b) / p for a, b, p, n in
                   zip(left, right, probabilities, counts, strict=True))

    lo, hi = F(0), F(1)
    if slope(lo) <= 0:
        lo = hi = F(0)
    elif slope(hi) >= 0:
        lo = hi
    else:
        for _ in range(iterations):
            middle = (lo + hi) / 2
            derivative = slope(middle)
            if derivative == 0:
                lo = hi = middle
                break
            if derivative < 0:
                hi = middle
            else:
                lo = middle
    fitted = (lo + hi) / 2
    low = product_likelihood(mix(left, right, fitted), counts)
    maxima = [max(x, y) for x, y in zip(mix(left, right, lo), mix(left, right, hi), strict=True)]
    return low, product_likelihood(maxima, counts), fitted


def fit_two(rates, columns, counts, iterations):
    lower_columns = [[p[0] for p in column] for column in columns]
    upper_columns = [[p[1] for p in column] for column in columns]
    lower = F(-1)
    upper = F(0)
    best = None

    def record(lo, hi, indices, weights):
        nonlocal lower, upper, best
        upper = max(upper, hi)
        if lo > lower:
            lower = lo
            best = (indices, weights)

    units = [i for i, r in enumerate(rates) if r == 1]
    for i in units:
        record(product_likelihood(lower_columns[i], counts),
               product_likelihood(upper_columns[i], counts), (i,), (F(1),))
    for i, j, w in balanced_pairs(rates):
        record(product_likelihood(mix(lower_columns[i], lower_columns[j], w), counts),
               product_likelihood(mix(upper_columns[i], upper_columns[j], w), counts),
               (i, j), (w, 1 - w))
    for i, j in combinations(units, 2):
        lo, _, w = profile_segment(lower_columns[i], lower_columns[j], counts, iterations)
        _, hi, _ = profile_segment(upper_columns[i], upper_columns[j], counts, iterations)
        record(lo, hi, (i, j), (w, 1 - w))
    if best is None:
        raise ValueError("bank has no rate-one mixture")
    return lower, upper, best


def interval_vectors(columns, indices, weights):
    bounds = list(zip(*(columns[i] for i in indices), strict=True))
    return ([sum(w * pair[0] for w, pair in zip(weights, row, strict=True)) for row in bounds],
            [sum(w * pair[1] for w, pair in zip(weights, row, strict=True)) for row in bounds])


def cover_certificate(grid, states, observations, terms, current_low):
    divisor = grid["divisor"]
    floor, lo_rate, hi_rate = (F(grid[key]) for key in ("frequency_floor", "minimum_rate", "maximum_rate"))
    dual = F(grid.get("rate_multiplier", "0"))
    if (type(divisor) is not int or divisor < 1 or not 0 < floor <= F(1, states)
            or not 0 <= lo_rate <= 1 <= hi_rate):
        raise ValueError("invalid atom grid")
    errors = [cover_error(total_length(tree), states, floor, hi_rate, lo_rate, divisor)
              for tree, _, _ in observations]
    coefficients = [n / z for (_, _, n), z in zip(observations, current_low, strict=True)]

    def scores():
        for atom in matrix_grid(states, floor, lo_rate, hi_rate, divisor):
            upper = [p[1] for p in pattern_bounds(atom, observations, terms)]
            yield (sum(c * min(F(1), v + e)
                       for c, v, e in zip(coefficients, upper, errors, strict=True))
                   - dual * (atom[0] - 1))

    bound = max(scores()) + abs(dual) * (hi_rate - lo_rate) / divisor
    return bound / sum(n for _, _, n in observations)


def run(data):
    states = data["states"]
    if type(states) is not int or states < 2:
        raise ValueError("state count must be at least two")
    observations = [(parse_tree(entry["tree"]), tuple(entry["pattern"]), entry["count"])
                    for entry in data["observations"]]
    for tree, pattern, count in observations:
        if (not pattern or sorted(leaves(tree)) != list(range(len(pattern)))
                or any(i is not None and (type(i) is not int or not 0 <= i < states) for i in pattern)
                or type(count) is not int or count <= 0):
            raise ValueError("invalid fixed tree or observed pattern/count")
    if not observations:
        raise ValueError("at least one observation required")
    names = [a["name"] for a in data["bank"]]
    if len(names) != len(set(names)):
        raise ValueError("distinct matrix names required")
    atoms = [(F(a["rate"]), tuple(map(F, a["frequencies"])), tuple(map(F, a["flux"])))
             for a in data["bank"]]
    if any(len(freq) != states for _, freq, _ in atoms):
        raise ValueError("frequency vector has incorrect size")
    terms = data.get("poisson_terms", 16)
    iterations = data.get("weight_bisections", 48)
    if type(terms) is not int or terms < 0 or type(iterations) is not int or iterations < 0:
        raise ValueError("nonnegative integer iteration counts required")
    columns = [pattern_bounds(a, observations, terms) for a in atoms]
    rates = [a[0] for a in atoms]
    counts = [n for _, _, n in observations]
    lo, hi, (indices, weights) = fit_two(rates, columns, counts, iterations)
    current = data.get("incumbent")
    if current is not None:
        current_ids = tuple(names.index(name) for name in current)
        current_w = tuple(map(F, current.values()))
        if (any(w < 0 for w in current_w) or sum(current_w) != 1
                or sum(rates[i] * w for i, w in zip(current_ids, current_w, strict=True)) != 1):
            raise ValueError("incumbent must satisfy both weight and mean rate normalization")
    else:
        current_ids, current_w = indices, weights
    low, high = interval_vectors(columns, current_ids, current_w)
    result = {"fit": {names[i]: str(w) for i, w in zip(indices, weights, strict=True) if w},
              "best_two_likelihood_lower": str(lo), "best_two_likelihood_upper": str(hi)}
    if all(low):
        scores_high = [sum(n * pair[1] / p for n, pair, p in
                           zip(counts, column, low, strict=True)) for column in columns]
        scores_low = [sum(n * pair[0] / p for n, pair, p in
                          zip(counts, column, high, strict=True)) for column in columns]
        best_high, _, _ = oracle(rates, scores_high)
        best_low, move, new_weights = oracle(rates, scores_low)
        result["bank_gain_factor_per_site_upper"] = str(best_high / sum(counts))
        result["certified_improving_direction"] = (
            {names[i]: str(w) for i, w in zip(move, new_weights, strict=True)}
            if best_low > sum(counts) else None)
        if "continuous_cover" in data:
            result["continuous_gain_factor_per_site_upper"] = str(
                cover_certificate(data["continuous_cover"], states, observations, terms, low))
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(json.loads(args.data.read_text())), indent=2))
