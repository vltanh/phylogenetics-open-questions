"""Finite checks of the representation and the printed statistic, in exact arithmetic."""
from fractions import Fraction as F
from itertools import product


def shapes(labels):
    if len(labels) == 1:
        yield labels[0]
        return
    for cut in range(1, len(labels)):
        for left in shapes(labels[:cut]):
            for right in shapes(labels[cut:]):
                yield left, right


def height_assign(shape, limit):
    if isinstance(shape, int):
        yield 0, shape
        return
    for h in range(limit + 1):
        for la, lhs in height_assign(shape[0], h):
            for ra, rhs in height_assign(shape[1], h):
                yield h, ((h - la, lhs), (h - ra, rhs))


def tip_depths(tree, prefix=0):
    if isinstance(tree, int):
        return [prefix]
    return [d for length, child in tree for d in tip_depths(child, prefix + length)]


def recover(tree, d):
    if isinstance(tree, int):
        assert d == 0
        return 0, tree
    branches = []
    for length, subtree in tree:
        age, child = recover(subtree, d - length)
        assert d >= age
        branches.append((d - age, child))
    return d, tuple(branches)


def kernel(pi, copy, i, j):
    return copy * (i == j) + (1 - copy) * pi[j]


def main():
    count = 0
    for n in range(2, 6):
        for s in shapes(tuple(range(n))):
            for h, tree in height_assign(s, 3):
                assert set(tip_depths(tree)) == {h}
                assert recover(tree, h) == (h, tree)
                count += 1
    pi = tuple(F(i, 10) for i in (1, 2, 3, 4))
    checks = 0
    for x, y in product((F(0), F(1, 3), F(1)), repeat=2):
        for i,j in product(range(4), repeat=2):
            joined = sum(pi[k]*kernel(pi,x,k,i)*kernel(pi,y,k,j) for k in range(4))
            assert joined == pi[i]*kernel(pi,x*y,i,j)
            checks += 1
    for n in range(2, 1001):
        assert (2*n-3) - (n-1) == n-2
    assert 2*(F('-10130.14') - F('-10132.47')) == F('4.66')
    print(f'{count} clock representations, {checks} F81 root-suppression identities, '
          '999 dimension counts and the published comparison passed')


if __name__ == '__main__':
    main()
