"""Exact counts of unlabelled level-k directed multigraph generators."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement


@cache
def slots(active):
    return sum(a * j for a, j in active)


@cache
def intakes(active):
    """Choices for all incoming arcs of one target cycle, including phases."""
    single = Counter()
    double = Counter()
    for index, (a, j) in enumerate(active):
        for h in range(1, j + 1):
            single[(index, a * h, h)] = a
        if a % 2 == 0:
            double[((index, 1),), a // 2] = a // 2
    moves = Counter()

    def consume(degree, b, uses, weight):
        outgoing = list(active)
        for index, amount in uses:
            a, j = outgoing[index]
            if j < amount:
                return
            outgoing[index] = (a, j - amount)
        left = tuple(sorted((a, j) for a, j in outgoing if j))
        moves[b, degree, left] += weight

    for (index, b, h), n in single.items():
        consume(1, b, [(index, h)], n)
    for (uses, b), n in double.items():
        consume(2, b, uses, n)
    for x, y in combinations_with_replacement(single, 2):
        i, b, h = x
        j, c, k = y
        if c != b:
            continue
        n = single[x]
        ways = n * (n + 1) // 2 if x == y else n * single[y]
        consume(2, b, [(i, h), (j, k)], ways)
    return tuple((*entry, n) for entry, n in moves.items())


def coefficient(k, g):
    """Evaluate degree k assuming g[j] known for 0 < j < k."""

    @cache
    def fill(active, waiting, last, repeated, budget):
        if budget < 0 or slots(active) + slots(waiting) > 2 * budget:
            return Fraction()
        value = Fraction()
        if last:
            # End this nonempty batch, making its new sources available.
            nxt = tuple(sorted(active + waiting))
            value = fill(nxt, (), (), 0, budget) if nxt else Fraction(budget == 0)
        for b, deg, left, ways in intakes(active):
            for kind in (0, 1):
                label = (b, deg, kind)
                if label < last:
                    continue
                reps = repeated + 1 if label == last else 1
                # The first cycle of a batch has positive sign, each further cycle negative.
                weight = Fraction(-ways if last else ways, b * reps)
                if deg == 1 and kind == 0:
                    # A marked generator hangs from each ordinary leaf.
                    for j in range(1, min(k, budget // b + 1)):
                        value -= (
                            weight
                            * g[j]
                            * fill(left, waiting, label, reps, budget - j * b)
                        )
                else:
                    degree = 0 if kind == 0 else (2 if deg == 1 else 1)
                    new = tuple(sorted(waiting + ((b, degree),))) if degree else waiting
                    value += weight * fill(
                        left, new, label, reps, budget - (b if deg == 2 else 0)
                    )
        return value

    value = fill(((1, 2),), (), (), 0, k)
    fill.cache_clear()
    if value.denominator != 1:
        raise ArithmeticError(value)
    return int(value)


def counts(level):
    g = [0]
    for k in range(1, level + 1):
        g.append(coefficient(k, g))
    return g


if __name__ == "__main__":
    import argparse

    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("level", type=int)
    opt = p.parse_args()
    for k, count in enumerate(counts(opt.level)[1:], 1):
        print(k, count)
