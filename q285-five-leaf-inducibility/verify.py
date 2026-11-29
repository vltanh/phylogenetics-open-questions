"""Check all literal five-taxon restrictions through ten leaves and the rational certificate."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

LEAF = ()
CHERRY = (LEAF, LEAF)
QUARTET = (CHERRY, CHERRY)
TARGET = (LEAF, QUARTET)


def node(left, right):
    return tuple(sorted((left, right)))


@cache
def shapes(n):
    if n == 1:
        return (LEAF,)
    return tuple(sorted({node(left, right) for k in range(1, n // 2 + 1)
                         for left in shapes(k) for right in shapes(n - k)}))


@cache
def leaves(tree):
    return sum(map(leaves, tree)) if tree else 1


def restriction(tree, chosen, offset=0):
    if not tree:
        return LEAF if offset in chosen else None
    left, right = tree
    a = restriction(left, chosen, offset)
    b = restriction(right, chosen, offset + leaves(left))
    if a is None:
        return b
    if b is None:
        return a
    return node(a, b)


def vertex_sum(tree, n):
    if not tree:
        return 0
    left, right = tree
    a, b = leaves(left), leaves(right)
    return (n - a - b) * comb(a, 2) * comb(b, 2) + vertex_sum(left, n) + vertex_sum(right, n)


def gain(n, a, b):
    return Fraction(a * b * (a - b)**2 * (7 * (a + b) - 6 * n), 21)


def main():
    tested = 0
    for n in range(5, 11):
        for tree in shapes(n):
            actual = sum(restriction(tree, s) == TARGET for s in combinations(range(n), 5))
            assert actual == vertex_sum(tree, n)
            tested += 1
    weights = (3032479, 6064966, 15878291, 43275605, 118217296, 322975827, 882401523,
               2410881241, 6587521620, 18004153379, 49242991783, 135076876291, 787285729699)
    n = remaining = sum(weights)
    assert n == 10**12
    density = Fraction(1, 7)
    for a in weights[:-1]:
        b = remaining - a
        density += 30 * gain(n, a, b) / n**5
        remaining = b
    expected = Fraction(10813032457752971140573836271220086621304720510453660906803,
                        43750000000000000000000000000000000000000000000000000000000)
    assert density == expected
    assert density > Fraction(24715502760578219, 10**17)
    print(f"Checked all sampled restrictions of {tested} tree shapes.")
    print(f"Exact limiting certificate: {density}")


if __name__ == "__main__":
    main()
