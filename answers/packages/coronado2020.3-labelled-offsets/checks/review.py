"""Check fixed-offset interpolation, full variation bounds, and labelled cases."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

from offset import polynomial, spectrum


@cache
def trie_counts(h, s):
    """Build actual Colless scores by splitting marked addresses at each bit."""
    if h == 0:
        return Counter({0: 1}) if s <= 1 else Counter()
    available = 1 << (h - 1)
    counts = Counter()
    for a in range(max(0, s - available), min(s, available) + 1):
        b = s - a
        for left, nleft in trie_counts(h - 1, a).items():
            for right, nright in trie_counts(h - 1, b).items():
                counts[left + right + abs(a - b)] += nleft * nright
    return counts


def half_excess(h, s):
    scores = trie_counts(h, s)
    if not scores:
        return Counter()
    minimum = min(scores)
    assert all((z - minimum) % 2 == 0 for z in scores)
    return Counter({(z - minimum) // 2: count for z, count in scores.items()})


def interpolate(s, x):
    nodes = tuple(1 << h for h in range(s + 1))
    values = Counter()
    for h, y in enumerate(nodes):
        factor = prod(Fraction(x - z, y - z) for z in nodes if z != y)
        for excess, count in half_excess(h, s).items():
            values[excess] += factor * count
    assert all(value >= 0 and value.denominator == 1 for value in values.values())
    return +values


def count_labelled(n):
    """Enumerate fixed-label trees by setting the least label in the left shore."""
    @cache
    def run(label_mask):
        size = label_mask.bit_count()
        if size == 1:
            return Counter({0: 1})
        smallest = label_mask & -label_mask
        rest = label_mask ^ smallest
        labels = [1 << i for i in range(n) if rest & (1 << i)]
        hist = Counter()
        for k in range(len(labels)):
            for subset in combinations(labels, k):
                a = smallest + sum(subset)
                b = label_mask ^ a
                for q, u in run(a).items():
                    for r, v in run(b).items():
                        hist[q + r + abs(2 * (k + 1) - size)] += u * v
        return hist

    counts = run((1 << n) - 1)
    return counts[min(counts)]


def run():
    for s in range(9):
        for h in range(10):
            x = 1 << h
            expected = half_excess(h, s)
            assert interpolate(s, x) == spectrum(s, x) == expected
            assert sum(expected.values()) == comb(x, s)
            if s > 0 and x >= s:
                den = comb(x, s)
                limiting = {d: factorial(s) * a for (r, d), a in polynomial(s).items() if r == s}
                assert sum(limiting.values()) == 1
                tv = sum(abs(Fraction(expected[d], den) - limiting.get(d, 0))
                         for d in set(expected) | set(limiting)) / 2
                distinct = Fraction(prod(x - j for j in range(s)), x**s)
                assert tv <= 1 - distinct <= Fraction(comb(s, 2), x)
                if s == 4:
                    assert tv == Fraction(4, 7 * (x - 3))
    for n in range(1, 10):
        h = n.bit_length() - 1
        x = 1 << h
        actual = count_labelled(n)
        assert 2**(n - 1) * actual == factorial(n) * half_excess(h, n - x)[0]
        if n == x:
            assert 2**(n - 1) * actual == factorial(n)
        if n == x + 1:
            assert 2**(n - 1 - h) * actual == factorial(n)
        if n == 2 * x - 1:
            assert 2**(n - (h + 1)) * actual == factorial(n)
    print('Dyadic interpolation, full total variation and direct fixed-label enumeration passed.')


if __name__ == '__main__':
    run()
