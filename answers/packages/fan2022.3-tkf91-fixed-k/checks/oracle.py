"""Reconstruct word counts by flow elimination and compare finite bundle laws."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod


def observation(row, width, anchor):
    """Scan windows as the final letter arrives."""
    full = Counter()
    context = ()
    for letter in row:
        window = (*context, letter)
        if len(window) == width:
            full[window] += 1
            context = window[1:]
        else:
            context = window
    flow = Counter()
    for word, weight in full.items():
        flow[word[:-1]] += weight
        flow[word[1:]] -= weight
    retained = tuple(sorted((w, n) for w, n in full.items() if w[-1] != anchor))
    boundary = tuple(sorted((v, d) for v, d in flow.items() if d))
    return tuple(sorted(full.items())), (len(row), retained, boundary)


def reconstruct(alphabet, width, anchor, stats):
    """Solve for the omitted edges beginning at the farthest vertices."""
    length, retained, boundary = stats
    counts = Counter(dict(retained))
    residual = Counter(dict(boundary))
    for edge, weight in retained:
        residual[edge[:-1]] -= weight
        residual[edge[1:]] += weight
    root = (anchor,) * (width - 1)
    ordered = []
    for node in product(alphabet, repeat=width - 1):
        distance = max((j + 1 for j, digit in enumerate(node) if digit != anchor), default=0)
        if distance:
            ordered.append((distance, node))
    for _, node in sorted(ordered, reverse=True):
        edge = (*node, anchor)
        amount = residual.pop(node, 0)
        assert amount >= 0
        if amount:
            counts[edge] = amount
            residual[edge[1:]] += amount
    assert residual[root] == 0
    loop = max(0, length - width + 1) - counts.total()
    assert loop >= 0
    if loop:
        counts[(*root, anchor)] = loop
    return tuple(sorted(counts.items()))


def finite_projection():
    for alphabet, max_row in ((range(2), 8), (range(3), 6)):
        for width, anchor in product(range(1, 5), alphabet):
            for length in range(max_row + 1):
                for row in product(alphabet, repeat=length):
                    full, stats = observation(row, width, anchor)
                    assert reconstruct(alphabet, width, anchor, stats) == full


def bundle_laws(bundles, weights, root_weights, width):
    full, compressed = Counter(), Counter()
    normalizer = sum(weights)
    for m, q in enumerate(root_weights):
        for founders in product(range(len(bundles)), repeat=m):
            p = q * Fraction(prod(weights[j] for j in founders), normalizer ** m)
            rows = [sum((bundles[j][i] for j in founders), ()) for i in range(2)]
            scores = [observation(row, width, 0) for row in rows]
            complete = tuple((len(row), score[0]) for row, score in zip(rows, scores, strict=True))
            reduced = tuple(score[1] for score in scores)
            full[(m, complete)] += p
            compressed[(m, reduced)] += p
    assert full.total() == compressed.total() == 1
    return full, compressed


def total_variation(p, q):
    return sum(abs(p[x] - q[x]) for x in p.keys() | q.keys()) / 2


def finite_bundle_comparison():
    bundles = [((), (1,)), ((0,), ()), ((1, 0), (0, 0)), ((0, 1), (1, 0))]
    root_weights = [Fraction(1, 8), Fraction(1, 8), Fraction(1, 4), Fraction(1, 2)]
    for width in range(1, 5):
        p, p_reduced = bundle_laws(bundles, (3, 2, 1, 4), root_weights, width)
        q, q_reduced = bundle_laws(bundles, (1, 4, 3, 2), root_weights, width)
        exact = total_variation(p, q)
        assert 0 < exact < 1
        assert exact == total_variation(p_reduced, q_reduced)
        # Place the masses on a common grid with cells of volume 1/27.
        densities = ((27 * p_reduced[x], 27 * q_reduced[x])
                     for x in p_reduced.keys() | q_reduced.keys())
        assert sum(abs(a - b) * Fraction(1, 54) for a, b in densities) == exact


if __name__ == '__main__':
    finite_projection()
    finite_bundle_comparison()
    print('Exact flow recovery and synthetic bundle TV comparisons passed.')
