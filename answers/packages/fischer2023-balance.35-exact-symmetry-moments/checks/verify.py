"""Compare against exact histograms from independent labelled-tree root splits."""
from collections import Counter
from fractions import Fraction
from math import comb
from moments import index_moments, moment_table


def direct(limit):
    rows = [None, {(): 1}]
    for n in range(2, limit + 1):
        current = Counter()
        for i in range(1, n):
            choices = comb(n - 1, i - 1)
            for a, left in rows[i].items():
                for b, right in rows[n - i].items():
                    current[tuple(sorted((a, b)))] += choices * left * right
        rows.append(current)
    return rows


def count(tree):
    return 0 if not tree else (tree[0] == tree[1]) + sum(map(count, tree))


if __name__ == "__main__":
    table = moment_table(36, 5)
    for n, shapes in enumerate(direct(13)[1:], start=1):
        s = [(count(t), weight) for t, weight in shapes.items()]
        for k in range(6):
            actual = Fraction(table[n][k], table[n][0])
            expected = Fraction(sum(w * x**k for x,w in s), sum(shapes.values()))
            assert expected == actual, (n,k)
    assert index_moments(4, table[4]) == (Fraction(8,5), Fraction(16,25))
    assert index_moments(5, table[5]) == (Fraction(17,7), Fraction(26,49))
    values = moment_table(1000)
    for n in range(1, 1001):
        assert values[n][0] == comb(2*n-2, n-1) // n
        if n <= 36:
            assert values[n] == table[n][:3]
    for n in (140, 250, 500, 1000):
        mean, variance = index_moments(n, values[n])
        print(n, f"{float(mean):.12f}", f"{float(variance):.12f}")
    mean, variance = index_moments(1000, values[1000])
    assert 727*mean.denominator < mean.numerator < 729*mean.denominator
    assert 104*variance.denominator < variance.numerator < 106*variance.denominator
