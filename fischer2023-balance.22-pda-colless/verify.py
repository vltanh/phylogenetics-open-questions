"""Exact PDA Colless moments. No external packages required."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb


@cache
def binom(k):
    return comb(2 * k, k)


def cat(k):
    return binom(k) // (k + 1)


def mean_total(k):
    correction = sum(binom(k - j) * binom(j // 2) * binom((j + 1) // 2)
                     for j in range(k + 1))
    return 4**k - correction


def totals_through(limit):
    """Stream the total first moments for internal sizes 0 through limit."""
    p_prev = q_prev = q_prev2 = 0
    p = power = 1
    for k in range(limit + 1):
        q = (8 * p_prev + 4 * q_prev + 16 * (2 * k - 3) * q_prev2) // (2 * (k + 1))
        yield power - p - q
        p_next = (4 * p + 16 * (2 * k + 1) * p_prev - 8 * q) // (2 * (k + 1))
        p_prev, p = p, p_next
        q_prev2, q_prev = q_prev, q
        power *= 4


def variances(means):
    """Evaluate the positive root-split sum for each size."""
    noise = [Fraction(0)]
    for k in range(1, len(means)):
        value = Fraction(0)
        for a in range(k):
            b = k - 1 - a
            delta = abs(b - a) + means[a] + means[b] - means[k]
            value += cat(a) * cat(b) * delta**2
        noise.append(value)
    return [sum(binom(k - j) * noise[j] for j in range(k + 1)) / cat(k)
            for k in range(len(means))]


def split_moments(limit):
    """Independent root recursion for the first and second raw totals."""
    first, second = [0], [0]
    for k in range(1, limit + 1):
        m1 = m2 = 0
        for a in range(k):
            b = k - 1 - a
            w = abs(a - b)
            count = cat(a) * cat(b)
            children = first[a] * cat(b) + cat(a) * first[b]
            m1 += children + w * count
            m2 += (second[a] * cat(b) + cat(a) * second[b] + 2 * first[a] * first[b]
                   + 2 * w * children + w*w * count)
        first.append(m1)
        second.append(m2)
    return first, second


@cache
def labelled_scores(labels):
    """Enumerate unordered labelled trees by putting the least label on the left."""
    if len(labels) == 1:
        return (0,)
    out = []
    for size in range(1, len(labels)):
        for rest in combinations(labels[1:], size - 1):
            left = (labels[0],) + rest
            right = tuple(x for x in labels if x not in left)
            toll = abs(len(left) - len(right))
            out.extend(l + r + toll for l in labelled_scores(left) for r in labelled_scores(right))
    return tuple(out)


def verify():
    limit = 100
    first, second = split_moments(limit)
    assert first == [mean_total(k) for k in range(limit + 1)] == list(totals_through(limit))
    means = [Fraction(v, cat(k)) for k, v in enumerate(first)]
    var = variances(means)
    for k, v in enumerate(var):
        assert v == Fraction(second[k], cat(k)) - means[k]**2
    for leaves in range(1, 9):
        data = labelled_scores(tuple(range(leaves)))
        exact_count = 1
        for odd in range(1, 2 * leaves - 2, 2):
            exact_count *= odd
        assert len(data) == exact_count
        avg = Fraction(sum(data), len(data))
        assert avg == means[leaves - 1]
        assert Fraction(sum(v*v for v in data), len(data)) - avg**2 == var[leaves - 1]
    print("Verified both moments by recursion through 101 leaves and by labelled enumeration through 8.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("leaves", type=int, nargs="?", help="compute both moments for n leaves")
    args = parser.parse_args()
    if args.leaves is None:
        verify()
    elif args.leaves < 1:
        parser.error("at least one leaf is required")
    else:
        values = [Fraction(v, cat(k)) for k, v in enumerate(totals_through(args.leaves - 1))]
        print("mean", values[-1])
        print("variance", variances(values)[-1])
