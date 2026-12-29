"""Exact finite checks for divergence, reset rewards and lattice smoothing."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, prod

from verify import block_family, count_words, retained


def divergence(counts):
    flow = Counter()
    for word, frequency in counts.items():
        flow[word[:-1]] += frequency
        flow[word[1:]] -= frequency
    return {context: amount for context, amount in flow.items() if amount}


def projected(row, width):
    return (len(row), tuple(sorted(retained(row, width, 0).items())))


def score(rows, width):
    alphabet = range(2)
    words = [word for word in product(alphabet, repeat=width) if word[-1] != 0]
    result = []
    for row in rows:
        counts = retained(row, width, 0)
        result.extend([len(row), *(counts[w] for w in words)])
    return tuple(result)


def check_divergence_projection():
    examples = 0
    for size, length in [(2, 9), (3, 6), (4, 5)]:
        for width in range(1, 5):
            fibers = {}
            h = width - 1
            for n in range(length + 1):
                for row in product(range(size), repeat=n):
                    full = count_words(row, width)
                    flow = divergence(full)
                    if n >= h:
                        expected = Counter([row[:h]])
                        expected.subtract([row[n - h:]])
                        assert flow == {key: value for key, value in expected.items() if value}
                    else:
                        assert not flow
                    key = (projected(row, width), tuple(sorted(flow.items())))
                    assert fibers.setdefault(key, full) == full
                    examples += 1
    return examples


def add_rows(a, b):
    return tuple(left + right for left, right in zip(a, b, strict=True))


def subtract(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def check_reset_rewards():
    cases = 0
    for width in range(1, 5):
        h = width - 1
        baseline, changes = block_family(range(2), width, 0)
        start = ((0,) * h, (0,) * h)
        marker_row = (0,) * (len(baseline) + 3)
        marker = (marker_row, marker_row)
        baseline_tuple = (baseline, baseline)
        default = score(add_rows(add_rows(start, baseline_tuple), marker), width)
        for row, idx in product(range(2), range(len(changes))):
            modified = list(baseline_tuple)
            modified[row] = list(changes.values())[idx]
            alternative = add_rows(add_rows(start, tuple(modified)), marker)
            shift = subtract(score(alternative, width), default)
            expected = row * len(changes) + idx
            assert shift == tuple(int(i == expected) for i in range(len(shift)))
            assert all((a[:h], a[len(a)-h:]) == (b[:h], b[len(b)-h:])
                       for a, b in zip(alternative, add_rows(add_rows(start, baseline_tuple), marker)))
            for exterior in [((1,), ()), ((1, 0), (1, 1, 0)), ((), (1,))]:
                left = add_rows(exterior, marker)
                cycle = add_rows(tuple(modified), marker)
                assert subtract(score(add_rows(left, cycle), width), score(left, width)) == (
                    subtract(score(add_rows(start, cycle), width), score(start, width))
                )
                cases += 1
    return cases


def compositions(total, parts):
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in compositions(total - first, parts - 1):
            yield (first,) + rest


def check_multinomial_translation():
    cases = 0
    for dimension, trials in product(range(1, 5), range(1, 17)):
        probabilities = {}
        for x in compositions(trials, dimension + 1):
            probabilities[x[1:]] = F(
                factorial(trials),
                (dimension + 1) ** trials * prod(factorial(c) for c in x)
            )
        assert sum(probabilities.values()) == 1
        for j in range(dimension):
            shifted = {tuple(c + (i == j) for i, c in enumerate(x)): p
                       for x, p in probabilities.items()}
            support = probabilities.keys() | shifted.keys()
            actual = sum(abs(probabilities.get(x, 0) - shifted.get(x, 0))
                         for x in support) / 2
            by_ratio = sum(p * max(0, 1 - F(x[j], trials - sum(x) + 1))
                           for x, p in probabilities.items())
            assert actual == by_ratio
            # C_d=8(d+1) follows from the displayed split of the expectation.
            assert trials * actual ** 2 <= 64 * (dimension + 1) ** 2
            cases += 1
    return cases


def check_birth_death_variance():
    cases = 0
    for mu, lam, u in product([F(3), F(2)], [F(1), F(3, 2)], [F(1, 3), F(3, 5)]):
        delta = mu - lam
        survival = delta * u / (mu - lam * u)
        continuation = lam * (1 - u) / (mu - lam * u)
        first = survival / (1 - continuation)
        second = survival * (1 + continuation) / (1 - continuation) ** 2
        assert first == u
        assert second - first ** 2 == (lam + mu) / delta * u * (1 - u)
        cases += 1
    return cases


if __name__ == '__main__':
    print(f'{check_divergence_projection()} exact divergence projections')
    print(f'{check_reset_rewards()} exact regenerative reset and basis reward checks')
    print(f'{check_multinomial_translation()} exact categorical translation comparisons')
    print(f'{check_birth_death_variance()} rational mortal-family variance checks')
