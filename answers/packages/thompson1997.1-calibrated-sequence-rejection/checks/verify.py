"""Compare two-pass marks, excursion scores and probability tables to enumeration."""
from fractions import Fraction
from itertools import product
from random import Random

from sequence_rejection import (
    absorption_tail,
    calibrated_threshold,
    display_mask,
    independent_model,
    integer_lattice,
    profile_scores,
    rejected_rows,
    row_severity,
)


def marked_components(mask):
    cuts = []
    start = None
    for j, mark in enumerate(mask + [False]):
        if mark and start is None:
            start = j
        elif not mark and start is not None:
            cuts.append((start, j))
            start = None
    return cuts


def all_losses(row):
    losses = [(0, 0, 0)]
    for left in range(len(row)):
        total = 0
        for right in range(left, len(row)):
            if row[right] is None:
                break
            total -= row[right]
            losses.append((total, left, right + 1))
    return losses


def brute_paths(initial, kernels):
    severities = {}

    def walk(state, j, row, probability):
        if j == len(kernels):
            severity = max(loss for loss, _, _ in all_losses(row))
            severities[severity] = severities.get(severity, 0) + probability
            return
        for target, score, mass in kernels[j][state]:
            if mass:
                walk(target, j + 1, row + [score], probability * mass)

    for state, probability in initial.items():
        if probability:
            walk(state, 0, [], probability)
    return severities


def patterned_model(rng, width):
    initial = {0: Fraction(2, 3), 1: Fraction(1, 3)}
    kernels = []
    for _ in range(width):
        gap = rng.randrange(5) == 0
        kernel = {}
        for prev in initial:
            first = Fraction(rng.randrange(4), 3)
            a, b = (None, None) if gap else (rng.randrange(-2, 3), rng.randrange(-2, 3))
            kernel[prev] = [(0, a, first), (1, b, 1 - first)]
        kernels.append(kernel)
    return initial, kernels


def main():
    rows = 0
    for n in range(7):
        for row in product([None, -2, -1, 0, 1, 2], repeat=n):
            alternatives = all_losses(row)
            total, left, right = min(alternatives, key=lambda x: (-x[0], x[2] - x[1], x[1]))
            assert total == row_severity(row)
            for clear_zeros in (False, True):
                marked = marked_components(display_mask(row, clear_zeros=clear_zeros))
                assert total == max([0] + [-sum(row[a:b]) for a, b in marked])
                if total:
                    assert (left, right) in marked
            rows += 1

    rng = Random(19971)
    tails = 0
    for _ in range(350):
        initial, kernels = patterned_model(rng, rng.randrange(9))
        distribution = brute_paths(initial, kernels)
        assert sum(distribution.values()) == 1
        alpha = Fraction(rng.randrange(11), 10)
        probabilities = [
            sum(mass for loss, mass in distribution.items() if loss >= h)
            for h in range(1, max(distribution) + 2)
        ]
        for h, tail in enumerate(probabilities, start=1):
            assert absorption_tail(initial, kernels, h) == tail
            tails += 1
        threshold = calibrated_threshold(initial, kernels, alpha)
        assert threshold == next(h for h, tail in enumerate(probabilities, start=1) if tail <= alpha)

    scores = profile_scores(["DAAAC-", "WAAACW", "WAAACW"], [1, 1, 1], {
        (a, b): 3 if a == b else -2 for a, b in product("DACW", repeat=2)
    })
    assert [row_severity(integer_lattice(row, 2)) for row in scores] == [4, 0, 0]
    assert rejected_rows([[-3, 1, -3, None, -2, -2], [3, -1, 3]], [5, 2]) == [0]
    coin = {-1: Fraction(1, 2), 1: Fraction(1, 2)}
    initial, kernels = independent_model([coin] * 3)
    assert absorption_tail(initial, kernels, 2) == Fraction(3, 8)
    initial, kernels = independent_model([coin, coin, {None: 1}, coin])
    assert absorption_tail(initial, kernels, 2) == Fraction(1, 4)
    print(f"{rows:,} exact row severities and component witnesses, {tails:,} Markov tails, and 350 calibrated cutoffs passed")


if __name__ == "__main__":
    main()
