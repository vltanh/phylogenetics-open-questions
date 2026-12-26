"""Exact finite-score routines and exhaustive checks on small profiles."""

from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random


def validated_model(initial, matrices, final, length):
    """Snapshot a nonnegative rational automaton with a finite horizon."""
    if type(length) is not int or length < 0:
        raise ValueError("length must be a nonnegative integer")
    initial = tuple(map(Q, initial))
    final = tuple(map(Q, final))
    matrices = tuple(tuple(tuple(map(Q, row)) for row in matrix) for matrix in matrices)
    states = len(initial)
    if not states or not matrices or len(final) != states or any(
        len(matrix) != states or any(len(row) != states for row in matrix)
        for matrix in matrices
    ):
        raise ValueError("state and alphabet dimensions must agree and be nonempty")
    if any(q < 0 for q in initial + final) or any(
        q < 0 for matrix in matrices for row in matrix for q in row
    ):
        raise ValueError("automaton weights must be nonnegative")
    return initial, matrices, final


def validated_null(null, alphabet):
    null = tuple(map(Q, null))
    if len(null) != alphabet or any(q <= 0 for q in null) or sum(null) != 1:
        raise ValueError("supply one positive null probability per letter with total mass one")
    return null


def combine(values, viterbi):
    return max(values, default=Q(0)) if viterbi else sum(values, start=Q(0))


def update(vector, matrix, viterbi):
    return tuple(
        combine((weight * row[j] for weight, row in zip(vector, matrix)), viterbi)
        for j in range(len(vector))
    )


def terminal(vector, weights, viterbi):
    return combine((left * right for left, right in zip(vector, weights)), viterbi)


def viterbi_endpoint(initial, matrices, final, length):
    initial, matrices, final = validated_model(initial, matrices, final, length)
    matrix = tuple(
        tuple(max(entry[i][j] for entry in matrices) for j in range(len(initial)))
        for i in range(len(initial))
    )
    vector = initial
    for _ in range(length):
        vector = update(vector, matrix, True)
    return terminal(vector, final, True)


def exact_tail(initial, matrices, final, null, length, threshold, viterbi):
    """Sum whole prefix cylinders whenever suffix bounds determine the event."""
    initial, matrices, final = validated_model(initial, matrices, final, length)
    null = validated_null(null, len(matrices))
    threshold = Q(threshold)
    lower = [final]
    upper = [final]
    for _ in range(length):
        lower.append(tuple(
            min(terminal(row, lower[-1], viterbi) for row in candidates)
            for candidates in zip(*matrices)
        ))
        upper.append(tuple(
            max(terminal(row, upper[-1], viterbi) for row in candidates)
            for candidates in zip(*matrices)
        ))
    accepted = Q(0)
    stack = [(initial, Q(1), length)]
    while stack:
        vector, mass, left = stack.pop()
        if terminal(vector, lower[left], viterbi) >= threshold:
            accepted += mass
        elif terminal(vector, upper[left], viterbi) >= threshold:
            stack.extend(
                (update(vector, matrix, viterbi), mass * probability, left - 1)
                for matrix, probability in zip(matrices, null)
            )
    return accepted


def rounded_law(initial, matrices, final, null, length, epsilon, viterbi):
    """Return the rounded law, distortion factor, and one best rounded word."""
    initial, matrices, final = validated_model(initial, matrices, final, length)
    null = validated_null(null, len(matrices))
    epsilon = Q(epsilon)
    if not 0 < epsilon <= 1:
        raise ValueError("the score tolerance must lie in (0, 1]")
    if not length:
        return Counter({terminal(initial, final, viterbi): Q(1)}), Q(1), ()
    growth = 1 + epsilon / length
    coefficients = [*initial, *final]
    coefficients.extend(value for matrix in matrices for row in matrix for value in row)
    low = min([Q(1)] + [value for value in coefficients if value > 0])
    high = max([Q(1)] + coefficients)
    minimum = low ** (length + 1) / growth**length
    maximum = high ** (length + 1) * len(initial)**length
    below_one = []
    while not below_one or below_one[-1] > minimum:
        next_value = below_one[-1] if below_one else Q(1)
        below_one.append(next_value / growth)
    grid = list(reversed(below_one)) + [Q(1)]
    while grid[-1] < maximum:
        grid.append(grid[-1] * growth)

    def round_down(value):
        if value == 0:
            return Q(0)
        index = bisect_right(grid, value) - 1
        assert index >= 0
        return grid[index]

    layers = {initial: Q(1)}
    witnesses = {initial: ()}
    for _ in range(length):
        next_layer = Counter()
        next_witnesses = {}
        for vector, mass in layers.items():
            for letter, (matrix, probability) in enumerate(zip(matrices, null)):
                new = tuple(round_down(value) for value in update(vector, matrix, viterbi))
                next_layer[new] += mass * probability
                next_witnesses.setdefault(new, witnesses[vector] + (letter,))
        layers = next_layer
        witnesses = next_witnesses
    scores = Counter()
    for vector, mass in layers.items():
        scores[terminal(vector, final, viterbi)] += mass
    best = max(layers, key=lambda vector: terminal(vector, final, viterbi))
    return scores, growth**length, witnesses[best]


def exhaustive_law(initial, matrices, final, null, length, viterbi):
    """Enumerate words and all state paths independently of score recurrences."""
    law = Counter()
    paths = list(product(range(len(initial)), repeat=length + 1))
    for word in product(range(len(null)), repeat=length):
        options = []
        mass = Q(1)
        for letter in word:
            mass *= null[letter]
        for path in paths:
            weight = initial[path[0]] * final[path[-1]]
            for i, letter in enumerate(word):
                weight *= matrices[letter][path[i]][path[i + 1]]
            options.append(weight)
        score = max(options) if viterbi else sum(options)
        law[score] += mass
    return law


def survival(law, threshold):
    return sum(mass for score, mass in law.items() if score >= threshold)


def check_certificates():
    rng = Random(824)
    count = 0
    for trial in range(56):
        size = 1 + trial % 3
        length = 1 + trial % 5
        alphabet = 2 + trial % 2
        weights = tuple(Q(i, 4) for i in range(7))
        initial = tuple(rng.choice(weights) for _ in range(size))
        final = tuple(rng.choice(weights) for _ in range(size))
        matrices = tuple(
            tuple(tuple(rng.choice(weights) for _ in range(size)) for _ in range(size))
            for _ in range(alphabet)
        )
        ratios = tuple(rng.randrange(1, 5) for _ in range(alphabet))
        null = tuple(Q(i, sum(ratios)) for i in ratios)
        for viterbi in (False, True):
            exact = exhaustive_law(initial, matrices, final, null, length, viterbi)
            approximate, factor, witness = rounded_law(
                initial, matrices, final, null, length, Q(2, 5), viterbi
            )
            assert sum(exact.values()) == sum(approximate.values()) == 1
            assert max(approximate) <= max(exact) <= factor * max(approximate)
            vector = initial
            for letter in witness:
                vector = update(vector, matrices[letter], viterbi)
            assert max(approximate) <= terminal(vector, final, viterbi) <= max(exact)
            if viterbi:
                assert max(exact) == viterbi_endpoint(initial, matrices, final, length)
            for threshold in sorted(set(exact) | {max(exact) + 1, Q(0)}):
                probability = survival(exact, threshold)
                assert probability == exact_tail(
                    initial, matrices, final, null, length, threshold, viterbi
                )
                assert survival(approximate, threshold) <= probability
                assert probability <= survival(approximate, threshold / factor)
                count += 1
    return count


def check_boundary_inputs():
    initial, matrices, final, null = ("3/2",), ((("2/3",),),), (2,), (1,)
    assert viterbi_endpoint(initial, matrices, final, 0) == 3
    assert exact_tail(initial, matrices, final, null, 1, "2", True) == 1
    assert exact_tail(initial, matrices, final, null, 1, "201/100", True) == 0
    assert rounded_law(initial, matrices, final, null, 0, "1/2", True) == (Counter({Q(3): Q(1)}), Q(1), ())
    for tolerance in (0, -1, 2):
        try:
            rounded_law(initial, matrices, final, null, 1, tolerance, True)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid rounding tolerance was accepted")


def check_low_information():
    checks = 0
    for denominator in range(2, 81):
        delta = Q(1, denominator)
        pm = (1 + delta, 1 - delta)
        prefix = Q(1, 2)
        p_null_length = Q(4, 27)
        for left, right in product(pm, repeat=2):
            single_paths = [Q(1, 3) * Q(1, 4) * prefix * odds / p_null_length
                            for odds in (left, left, right, right)]
            full_path = Q(1, 3) * Q(1, 4) * Q(1, 4) * left * right / p_null_length
            odds = single_paths + [full_path]
            expected_v = Q(9, 32) * max(left, right)
            expected_f = Q(9, 16) * (Q(1, 4) * left * right + left + right)
            assert max(odds) == expected_v
            assert sum(odds) == expected_f
            checks += 2
        for length in range(2, 9):
            p = Q(length, length + 2)
            t = Q(1, 4)
            assert p**(length - 1) * pm[0] > t**(length - 1) * pm[0]**length
            checks += 1
    return checks


def check_finite_saturation():
    """The two-match example with a proper geometric background insert."""
    totals = 0
    match = Q(9, 8)
    direct = Q(1, 4)
    for loop in (Q(1, 4), Q(2, 3), Q(5, 6), Q(9, 10)):
        for length in range(3, 100):
            p = Q(length, length + 2)
            if p <= loop:
                continue
            single = match / (3 * p)
            ungapped = direct * match**2 / (3 * p**2)
            gapped = (1 - direct) * (1 - loop) * match**2 / (3 * p**3)
            by_repetitions = [
                gapped * (loop / p)**k for k in range(length - 2)
            ]
            assert max([single, ungapped] + by_repetitions) == max(single, ungapped, gapped)
            totals += len(by_repetitions)
    return totals


if __name__ == "__main__":
    check_boundary_inputs()
    print(f"Verified {check_certificates()} rational tail queries, "
          f"{check_low_information()} low-information comparisons, and "
          f"{check_finite_saturation()} insert-repeat scores.")
