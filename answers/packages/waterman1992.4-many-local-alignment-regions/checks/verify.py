"""Independent Smith–Waterman checks of the marker family."""
from itertools import combinations_with_replacement
import json
from random import Random


def make_words(size):
    ordinary = tuple(combinations_with_replacement(range(1, size + 1), 2))
    left = [0]
    right = [0]
    for a, b in ordinary:
        left.extend((a, 0))
        right.extend((b, 0))
    return ordinary, left, right


def substitution(pairs, mask):
    marker_score = 2 * len(pairs) + 1
    scores = {pair: -1 if mask >> i & 1 else -3 for i, pair in enumerate(pairs)}

    def score(a, b):
        if a == b == 0:
            return marker_score
        return scores.get((min(a, b), max(a, b)), -3)

    return score


def best_with_summaries(left, right, score):
    """Keep all maximizing summary vectors for short cases only."""
    alpha = max(*left, *right) + 1
    coordinates = {pair: i for i, pair in enumerate(
        combinations_with_replacement(range(alpha), 2))}
    empty = (0,) * (len(coordinates) + 1)

    def extend(values, k):
        for counts in values:
            yield counts[:k] + (counts[k] + 1,) + counts[k + 1:]

    prior = [(0, {empty}) for _ in range(len(right) + 1)]
    maximum, winners = 0, {empty}
    for a in left:
        row = [(0, {empty})]
        for j, b in enumerate(right, start=1):
            diag, up, previous = prior[j - 1], prior[j], row[-1]
            alternatives = [
                (0, [empty]),
                (diag[0] + score(a, b),
                 extend(diag[1], coordinates[min(a, b), max(a, b)])),
                (up[0] - 1, extend(up[1], len(empty) - 1)),
                (previous[0] - 1, extend(previous[1], len(empty) - 1)),
            ]
            value = max(x[0] for x in alternatives)
            summaries = {c for v, candidates in alternatives if v == value
                         for c in candidates}
            row.append((value, summaries))
            if value > maximum:
                maximum, winners = value, summaries.copy()
            elif value == maximum:
                winners.update(summaries)
        prior = row
    return maximum, winners


def score_only(left, right, score):
    previous = [0] * (len(right) + 1)
    best = 0
    for a in left:
        row = [0]
        for j, b in enumerate(right, start=1):
            row.append(max(0, row[-1] - 1, previous[j] - 1,
                           previous[j - 1] + score(a, b)))
        best = max(best, *row)
        previous = row
    return best


def main():
    small = 0
    for size in range(1, 4):
        pairs, left, right = make_words(size)
        d = len(pairs)
        for mask in range(2 ** d):
            count = mask.bit_count()
            score = substitution(pairs, mask)
            value, summaries = best_with_summaries(left, right, score)
            expected_counts = (d + 1,) + (0,) * size + tuple(
                (mask >> i) & 1 for i in range(d)
            ) + (2 * (d - count),)
            assert summaries == {expected_counts}
            assert value == (d + 1) * (2 * d + 1) - 2 * d + count
            small += 1
    pairs, left, right = make_words(19)
    d = len(pairs)
    assert d == 190 and len(left) == len(right) == 381
    masks = [0, 1, (1 << d) - 1, Random(1992).getrandbits(d)]
    for mask in masks:
        assert score_only(left, right, substitution(pairs, mask)) == (
            (d + 1) * (2 * d + 1) - 2 * d + mask.bit_count()
        )
    print(json.dumps({
        "short_instances_all_optimal_summaries": small,
        "protein_alphabet_instances_DP_score": len(masks),
        "protein_sequence_length": len(left),
        "protein_region_lower_bound": str(2 ** d),
    }, indent=2))


if __name__ == "__main__":
    main()
