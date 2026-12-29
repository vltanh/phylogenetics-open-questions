"""Exact checks of additive depth scores and dyadic majorization on unordered shapes."""
from fractions import Fraction
from functools import cache
from itertools import accumulate, combinations_with_replacement, product


@cache
def shapes(n):
    if n == 1:
        return ((),)
    result = []
    for a in range(1, n // 2 + 1):
        left, right = shapes(a), shapes(n-a)
        pairs = combinations_with_replacement(left, 2) if a == n-a else product(left, right)
        result.extend(pairs)
    return tuple(result)


def depths(tree):
    if tree == ():
        return (0,)
    return tuple(1 + x for child in tree for x in depths(child))


def entropy_masses(ds):
    return tuple(2**(-Fraction(d)) for d in sorted(ds))


def power_prefix(masses):
    return tuple(accumulate(masses))


def add(f, ds):
    return sum(f[d] for d in ds)


def test():
    cases = 0
    for n in range(2, 17):
        k = n.bit_length()-1
        shallow, deep = 2**(k+1)-n, 2*n-2**(k+1)
        band = [k]*shallow + [k+1]*deep
        minmass = power_prefix(entropy_masses(band))
        comb = [*range(1, n-1), n-1, n-1]
        maxmass = power_prefix(entropy_masses(comb))
        costs = [[d for d in range(n)], [d*d for d in range(n)],
                 [2**(-2*Fraction(d)) for d in range(n)],
                 [-d * 2**(-Fraction(d)) for d in range(n)]]
        # General strict second differences, including nonmonotone raw leaf costs.
        f = [Fraction(13), Fraction(2)]
        for depth in range(1, n-1):
            f.append((f[-1] + depth*depth - 8)/2)
        costs.append(f)
        baseline = [add(f, band) for f in costs]
        for tree in shapes(n):
            ds = depths(tree)
            in_band = all(k <= d <= k+1 for d in ds)
            prefix = power_prefix(entropy_masses(ds))
            assert all(a <= b <= c for a, b, c in zip(minmass, prefix, maxmass))
            assert prefix[-1] == 1
            for f, lower in zip(costs, baseline):
                actual = add(f, ds)
                assert actual >= lower and (actual == lower) == in_band
            assert sum(d not in (k, k+1) for d in ds) <= 2*(sum(ds)-sum(band))
            cases += 1
    print(f"Checked {cases:,} unlabelled rooted binary shapes on 2–16 leaves.")
    print("Majorization extremes and five additive loss families passed.")
    print("Sackin stability bound passed on every shape.")


if __name__ == '__main__':
    test()
