"""Check directional marks by direct interval sums and calibration by permutation."""

from fractions import Fraction
from itertools import permutations, product

from terminal_trim import allow_trim, forward_marks, low_scoring_marks, optimal_cut, profile_scores


def interval_marks(scores):
    start = 0
    raw = []
    for end, score in enumerate(scores):
        if score is None:
            raw.append(False)
            start = end + 1
        else:
            raw.append(any(sum(scores[left:end + 1]) < 0 for left in range(start, end + 1)))
    answer = list(raw)
    start = 0
    while start < len(scores):
        if not raw[start]:
            start += 1
            continue
        end = start + 1
        while end < len(scores) and raw[end]:
            end += 1
        last = max(j for j in range(start, end) if scores[j] < 0)
        answer[last + 1:end] = [False] * (end - last - 1)
        start = end
    return answer


def check_marks():
    for length in range(7):
        for scores in product((None, -2, -1, 0, 1, 3), repeat=length):
            first = interval_marks(scores)
            second = interval_marks(scores[::-1])[::-1]
            assert forward_marks(scores) == first
            assert low_scoring_marks(scores) == [a and b for a, b in zip(first, second)]

    scores = {"AA": 5, "AB": -4, "BA": -3, "BB": 3}
    alignment = ["AA-B", "B-BA", "BA-A", "ABBB"]
    weights = [Fraction(1, 4), Fraction(3, 2), Fraction(2), Fraction(1, 8)]
    matrix = {tuple(pair): score for pair, score in scores.items()}
    expected = [[None if symbol == "-" else (
        sum(weights[j] * scores[symbol + other[col]] for j, other in enumerate(alignment)
            if i != j and other[col] != "-")
        / sum(weight for j, weight in enumerate(weights) if i != j))
        for col, symbol in enumerate(row)] for i, row in enumerate(alignment)]
    assert profile_scores(alignment, weights, matrix) == expected


def check_validation_and_calibration():
    for occupied in ([[1, -1]], [[0, 2]], [[0]]):
        try:
            optimal_cut([1, -1], occupied, [0])
        except ValueError:
            pass
        else:
            raise AssertionError("malformed occupancy accepted")
    for scores in ((1, 0, 0), (2, 2, 1), (3, 3, 3), (0, 0, 0), (7, 2, 0, 3)):
        orders = list(permutations(scores))
        for numerator in range(len(scores) + 1):
            alpha = Fraction(numerator, len(scores))
            probability = Fraction(sum(allow_trim(o[0], o[1:], alpha) for o in orders), len(orders))
            assert probability <= alpha
    assert not allow_trim(100, [0] * 18, "1/20")
    assert allow_trim(100, [0] * 19, "1/20")
    assert not allow_trim(0, [0] * 20, 1)


if __name__ == "__main__":
    check_marks()
    check_validation_and_calibration()
    print("Interval-sum mask, rational profile and permutation rank checks passed")
