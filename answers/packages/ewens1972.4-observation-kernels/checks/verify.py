"""Exact coefficient rows and an independent check of the two-mobility example."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


def partitions(n):
    """Restricted growth strings label blocks by their first occurrence."""
    if n == 0:
        yield ()
        return
    for previous in partitions(n - 1):
        for block in range(max(previous, default=-1) + 2):
            yield (*previous, block)


def fair_readout(partition):
    sizes = list(Counter(partition).values())
    counts = Counter()
    for marks in product((0, 1), repeat=len(sizes)):
        total = sum(size * mark for size, mark in zip(sizes, marks))
        counts[min(total, len(partition) - total)] += 1
    return {report: Fraction(count, 2 ** len(sizes)) for report, count in counts.items()}


def coefficient_rows(n, readout):
    """Readout returns a mapping from report to exact rational probability."""
    rows = {}
    for partition in partitions(n):
        sizes = Counter(partition)
        weight = prod(factorial(size - 1) for size in sizes.values())
        probabilities = readout(partition)
        if sum(probabilities.values()) != 1 or any(p < 0 for p in probabilities.values()):
            raise ValueError(f"invalid channel row for {partition}")
        for report, p in probabilities.items():
            row = rows.setdefault(report, [Fraction(0) for _ in range(n + 1)])
            row[len(sizes)] += p * weight
    return rows


def profiles(rows):
    return {report: tuple(value / sum(row) for value in row)
            for report, row in rows.items() if sum(row) > 0}


def exact_size(rows, rule, alpha, cell):
    """A null cell satisfies the unnormalized identities from Theorem 3."""
    return all(sum((rule[y] - alpha) * rows[y][k] for y in cell) == 0
               for k in range(len(next(iter(rows.values())))))


def rank(matrix):
    """Row reduction over the rationals, with one pivot per independent row."""
    reduced = [[Fraction(x) for x in row] for row in matrix]
    pivots = 0
    for col in range(len(reduced[0])):
        pivot = next((i for i in range(pivots, len(reduced)) if reduced[i][col]), None)
        if pivot is None:
            continue
        reduced[pivots], reduced[pivot] = reduced[pivot], reduced[pivots]
        lead = reduced[pivots]
        for row in reduced[pivots + 1:]:
            scale = row[col] / lead[col]
            for j in range(col, len(row)):
                row[j] -= scale * lead[j]
        pivots += 1
    return pivots


def admits_power(rows, q):
    """Rows must include each possible alternative report, even a null-impossible one."""
    if set(q) != set(rows) or sum(q.values()) != 1 or any(x < 0 for x in q.values()):
        raise ValueError("provide a probability on the same report space")
    return rank([row + [q[y]] for y, row in rows.items()]) > rank(list(rows.values()))


def rising(t, n):
    return prod(t + i for i in range(n))


def evaluate(row, t):
    return sum(value * t**i for i, value in enumerate(row))


def verify():
    # The Blackwell–MacQueen two-colour urn gives a separate beta-binomial
    # law for the number of copies with a prescribed first mobility.
    for n in range(8):
        rows = coefficient_rows(n, fair_readout)
        for t in map(Fraction, (1, 2, "3/2")):
            expected = Counter()
            for m in range(n + 1):
                expected[min(m, n - m)] += (comb(n, m) * rising(t / 2, m)
                                             * rising(t / 2, n - m) / rising(t, n))
            assert sum(expected.values()) == 1
            assert {y: evaluate(row, t) / rising(t, n) for y, row in rows.items()} == expected

    rows = coefficient_rows(4, fair_readout)
    ratios = [evaluate(rows[1], t) / evaluate(rows[2], t) for t in (1, 2)]
    assert ratios == [Fraction(20, 9), Fraction(2)]
    assert profiles(rows)[1] != profiles(rows)[2]
    # A readout independent of the partition has identical normalized rows.
    coin = coefficient_rows(4, lambda _: {0: Fraction(1, 2), 1: Fraction(1, 2)})
    assert profiles(coin)[0] == profiles(coin)[1]
    rule = {0: Fraction(0), 1: Fraction(1)}
    assert exact_size(coin, rule, Fraction(1, 2), coin.keys())
    assert admits_power(coin, {0: Fraction(1, 4), 1: Fraction(3, 4)})
    assert not admits_power(coin, {0: Fraction(1, 2), 1: Fraction(1, 2)})
    print("Exact two-colour urn agreement for n = 0 through 7 at three concentrations.")
    print("n = 4, rows indexed by minor mobility count, columns k = 0 through 4:")
    for y, row in sorted(rows.items()):
        print(f"  {y}: " + ", ".join(map(str, row)))
    print(f"Odds of 3+1 versus 2+2 at concentrations 1 and 2: {ratios[0]}, {ratios[1]}")
    print("Exact size and power decisions passed on the two-report channel.")


if __name__ == "__main__":
    verify()
