"""Exact tests of flip counts and the strict score gap."""
from functools import cache
from math import prod


def join(a, b):
    red, blue, fields = a
    pink, cyan, other = b
    opposed = (red & cyan) | (blue & pink)
    add = opposed
    bit = []
    for x, y in zip(fields, other):
        bit.append(x ^ y ^ add)
        add = (x & y) | ((x ^ y) & add)
    assert not add
    return ((red | pink) & ~opposed, (blue | cyan) & ~opposed, tuple(bit))


def layers(z):
    x, y, w = z[2]
    return x & ~y & ~w, ~x & y & ~w, x & y & ~w, w & ~x & ~y


def tests(n):
    m = 1 << (n - 1)
    all_bits = (1 << m) - 1
    red = [sum(1 << j for j in range(m) if j >> i & 1) for i in range(n)]
    leaves = [(r, all_bits ^ r, (0, 0, 0)) for r in red]

    @cache
    def shapes(size):
        if size == 1:
            return ('.',)
        return tuple((a, b) for j in range(1, size // 2 + 1)
                     for a in shapes(j) for b in shapes(size - j)
                     if 2*j < size or str(a) <= str(b))

    def label(t, it):
        if t == '.':
            return next(it)
        return label(t[0], it), label(t[1], it)

    def value(t):
        if isinstance(t, int):
            return leaves[t]
        return join(value(t[0]), value(t[1]))

    def sankoff(t, j):
        if isinstance(t, int):
            a = j >> t & 1
            return a * n, (1-a) * n
        (a, b), (c, d) = (sankoff(child, j) for child in t)
        return min(a, b+1) + min(c, d+1), min(b, a+1) + min(d, c+1)

    def verify(t):
        scores = [min(sankoff(t, j)) for j in range(m)]
        z = value(t)
        assert max(scores) <= n // 2
        for j, k in enumerate(scores):
            assert k == sum(((b >> j) & 1) << r for r, b in enumerate(z[2]))
            if not k:
                continue
            for color in (0, 1):
                pos = [i for i in range(n) if (j >> i) & 1 == color]
                delta = [scores[j ^ (1 << i if i < n-1 else m-1)] - k for i in pos]
                assert all(abs(v) <= 1 for v in delta)
                defect = 2*k - delta.count(0) - 2*delta.count(-1)
                assert defect >= int(1 in delta)
        return layers(z)

    @cache
    def subtrees(mask):
        if mask & (mask-1) == 0:
            return (leaves[mask.bit_length()-1],)
        results = []
        left = (mask-1) & mask
        while left:
            if left > mask ^ left:
                for a in subtrees(left):
                    for b in subtrees(mask ^ left):
                        results.append(join(a, b))
            left = (left-1) & mask
        return tuple(results)

    trees = [verify((label(t, iter(range(n-1))), n-1)) for t in shapes(n-1)]
    deck = [(a, b) for a, b, _, _ in trees]
    sizes = [r.bit_count() for r in trees[0]]
    assert sizes[0] == 2*n-3
    minimum, matched = m, 0
    for subtree in subtrees(m-1):
        a, b, c, d = v = layers(join(subtree, leaves[-1]))
        assert sizes == [r.bit_count() for r in v]
        for edge, layer in deck:
            if edge == a:
                matched += 1
                assert layer == b
                continue
            lost = (layer & a).bit_count()
            gain = (layer & c).bit_count() + 2*(layer & d).bit_count()
            assert lost <= (edge & ~a).bit_count()
            if n == 9:
                assert gain > (edge & ~a).bit_count()
            minimum = min(minimum, gain-lost)
    assert matched == len(deck)
    assert len(subtrees(m-1)) == prod(range(3, 2*n-4, 2))
    print(f'n={n}, minimum distinct score-two gap {minimum}')
    return minimum


if __name__ == '__main__':
    assert tests(8) < 0 < tests(9)
