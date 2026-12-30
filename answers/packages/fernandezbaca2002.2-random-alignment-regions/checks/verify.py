"""Replay grid, convex-envelope and sparse-alphabet identities exactly."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


def match_points(first, second):
    return tuple((i + 1, j + 1) for i, a in enumerate(first)
                 for j, b in enumerate(second) if a == b)


def exposed(summaries, lower):
    """Summary is (number of matches, one-sided gap count)."""
    winners = set()
    for w, g in summaries:
        left, right = Fraction(lower), None
        for other_w, other_g in summaries:
            if g == other_g:
                if other_w > w:
                    break
                continue
            crossing = Fraction(w - other_w, g - other_g)
            if g < other_g:
                left = max(left, crossing)
            elif right is None or crossing < right:
                right = crossing
        else:
            if right is None or left < right:
                winners.add((w, g))
    return winners


def grid_summaries(n, points):
    """Independent global DP retaining all reachable scores, including dominated scores."""
    point_set = set(points)
    grid = {(0, 0): {(0, 0)}}
    for i in range(n + 1):
        for j in range(n + 1):
            if i == j == 0:
                continue
            candidates = set()
            # g is the number of horizontal moves at the final balanced vertex.
            if i:
                candidates.update(grid[i - 1, j])
            if j:
                candidates.update((w, g + 1) for w, g in grid[i, j - 1])
            if i and j:
                candidates.update((w + int((i, j) in point_set), g)
                                  for w, g in grid[i - 1, j - 1])
            grid[i, j] = candidates
    return grid[n, n]


def chain_summaries(points):
    """Least cumulative offset variation for each chain size and last point."""
    ending = {}
    minima = {0: 0}
    for x, y in sorted(points):
        d = x - y
        costs = {1: abs(d)}
        for (prev_x, prev_y), prev_costs in ending.items():
            if not (prev_x < x and prev_y < y):
                continue
            variation = abs(d - (prev_x - prev_y))
            for k, cost in prev_costs.items():
                candidate = cost + variation
                costs[k + 1] = min(candidate, costs.get(k + 1, candidate))
        ending[x, y] = costs
        for k, cost in costs.items():
            final_cost = Fraction(cost + abs(d), 2)
            minima[k] = min(final_cost, minima.get(k, final_cost))
    return set(minima.items())


@cache
def check_grid(n, points):
    true = grid_summaries(n, points)
    total = exposed(true, -1)
    positive = exposed(true, 0)
    candidates = chain_summaries(points)
    assert positive == exposed(candidates, 0), (n, points)
    longest = max(w for w, _ in true)
    assert total == positive | {(longest, n - longest)}
    k = len(positive) - 1
    assert k <= longest and k**3 <= 32 * n * longest
    if any(w == longest and g < n - longest for w, g in candidates):
        assert len(total) == len(positive) + 1
    return len(total)


def equality_types(length):
    """Every set partition of the sites, with blocks numbered in encounter order."""
    def extend(prefix, count):
        if len(prefix) == length:
            yield tuple(prefix), count
        else:
            for letter in range(count + 1):
                yield from extend(prefix + [letter], max(count, letter + 1))
    return extend([], 0)


def sparse_numerator(n):
    by_blocks = Counter()
    partitions = 0
    size = 2 * n
    for word, blocks in equality_types(size):
        by_blocks[blocks] += check_grid(n, match_points(word[:n], word[n:]))
        partitions += 1
    # Convert the falling factorial basis (q)_k into the ordinary basis.
    numerator = [0] * (size + 1)
    factorial = [1]
    for k in range(1, size + 1):
        larger = [0] * (k + 1)
        for degree, coefficient in enumerate(factorial):
            larger[degree] -= (k - 1) * coefficient
            larger[degree + 1] += coefficient
        factorial = larger
        for degree, coefficient in enumerate(factorial):
            numerator[degree] += by_blocks[k] * coefficient
    assert numerator[size] == 2
    assert numerator[size - 1] == n * (n - 1) - 2
    return {"n": n, "partitions": partitions, "ascending_coefficients": numerator}


def interleaving_results():
    exposed_count = Counter()
    total_count = Counter()
    for ordered in combinations(range(1, 29), 4):
        for order in ("xxyy", "xyxy", "xyyx", "yyxx", "yxyx", "yxxy"):
            xs = [value for value, coordinate in zip(ordered, order) if coordinate == "x"]
            ys = [value for value, coordinate in zip(ordered, order) if coordinate == "y"]
            points = tuple(zip(xs, ys))
            expected = False
            d1, d2 = xs[0] - ys[0], xs[1] - ys[1]
            if d1 * d2 < 0:
                expected = abs(d1) != abs(d2)
            elif min(abs(d1), abs(d2)) * 2 < max(abs(d1), abs(d2)):
                expected = True
            got = len(exposed(chain_summaries(points), 0)) == 3
            assert got == expected
            exposed_count[order] += int(got)
            total_count[order] += 1
    # Exponential spacing calculations for the six equiprobable orders.
    mixed = Fraction(1)
    separate = 2 * Fraction(1, 3)
    overlapping = 2 * Fraction(1, 2) * Fraction(1, 3)
    exposed_given_two = (mixed + separate + overlapping) / 6
    assert exposed_given_two == Fraction(1, 3)
    return {
        "grid_positive_intermediate": dict(sorted(exposed_count.items())),
        "grid_cases_each": total_count["xyxy"],
        "continuous_probability_of_four_total_regions": str(exposed_given_two),
        "quadratic_coefficient_of_limiting_mean": str((1 + exposed_given_two) / 2 - 1),
    }


def verify():
    words_checked = 0
    for q, max_length in ((2, 5), (3, 4)):
        for n in range(1, max_length + 1):
            words = tuple(product(range(q), repeat=n))
            for first, second in product(words, repeat=2):
                check_grid(n, match_points(first, second))
                words_checked += 1
    singletons = 0
    for n in range(2, 8):
        assert check_grid(n, ()) == 2
        for i, j in product(range(1, n + 1), repeat=2):
            assert check_grid(n, ((i, j),)) == 2 + int(0 < abs(i - j) < n - 1)
            singletons += 1
    return {
        "ordered_word_pairs_checked": words_checked,
        "singleton_clouds_checked": singletons,
        "exact_mean_numerators": [sparse_numerator(n) for n in (2, 3, 4)],
        "two_point_limits": interleaving_results(),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    options = parser.parse_args()
    output = json.dumps(verify(), indent=2) + "\n"
    target = Path(__file__).with_name("results.json")
    if options.write:
        target.write_text(output)
    else:
        assert output == target.read_text(), "Verification output disagrees with results.json"
    print(output, end="")
