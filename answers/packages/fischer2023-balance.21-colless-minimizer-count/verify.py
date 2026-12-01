"""Independent tree, unrestricted-dynamic-programming, and dyadic-mask checks."""
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb

from colless_counts import coefficients, count, digit_total, dyadic_count, splits, substitution_coefficients


@cache
def shapes(n):
    if n == 1:
        return ((),)
    result = []
    for a in range(1, n//2+1):
        b = n-a
        left = shapes(a)
        pairs = combinations_with_replacement(left, 2) if a == b else product(left, shapes(b))
        result.extend(pairs)
    return tuple(result)


def score(t):
    if not t:
        return 1, 0
    a, x = score(t[0])
    b, y = score(t[1])
    return a+b, x+y+abs(a-b)


def unrestricted(limit):
    """Optimize over all sister sizes, without a digit-sum or two-depth hypothesis."""
    cost = [0]*(limit+1)
    ways = [1]*(limit+1)
    for n in range(2, limit+1):
        row = [(cost[a]+cost[n-a]+n-2*a, a, n-a) for a in range(1, n//2+1)]
        cost[n] = min(v for v, _, _ in row)
        ways[n] = sum(ways[a]*ways[b] if a < b else comb(ways[a]+1, 2)
                      for v, a, b in row if v == cost[n])
    return ways


def mask_stats(mask, width):
    """Canonicalize using literal sibling exchanges. Compute the reward independently."""
    if width == 1:
        return mask, mask, 0
    half = width//2
    x, a, gx = mask_stats(mask & ((1 << half)-1), half)
    y, b, gy = mask_stats(mask >> half, half)
    u, v = sorted((x, y))
    return (u << half) | v, a+b, gx+gy+min(a, b)


def test():
    total = 0
    for n in range(1, 17):
        scores = [score(t)[1] for t in shapes(n)]
        assert scores.count(min(scores)) == count(n), n
        total += len(scores)
    print(f"All {total:,} unordered shapes on one through sixteen leaves passed.")
    ordinary = unrestricted(1025)
    for n in range(1, 258):
        assert count(n) == ordinary[n], n
    for h in range(1, 10):
        for s in range(min(15, 2**h)+1):
            assert dyadic_count(h, s) == ordinary[2**h+s], (h,s)
            assert dyadic_count(h, s) == ordinary[2**(h+1)-s], (h,s)
    for h in range(5):
        width = 1 << h
        classes = [set() for _ in range(width+1)]
        for mask in range(1 << width):
            key, s, gain = mask_stats(mask, width)
            if gain == sum(i.bit_count() for i in range(s)):
                classes[s].add(key)
        assert all(len(group) == dyadic_count(h, s) for s, group in enumerate(classes))
    print("Compared with all-split optimization through 257 leaves and mirrored samples through 1,024.")
    print("Literal masks and sibling-swap classes passed through sixteen available slots.")
    for s in range(1, 16):
        c = coefficients(s)
        assert len(c) == s and c[-1] > 0 and min(c) >= 0, (s,c)
        assert digit_total(s) == sum(i.bit_count() for i in range(s))
        assert c == substitution_coefficients(s)
        print(f"offset {s:2}: {c}")
    for s in range(1, 2049):
        exhaustive = tuple((a,s-a) for a in range(1, s//2+1)
                           if digit_total(a)+digit_total(s-a)+a == digit_total(s))
        assert splits(s) == exhaustive, s
    print("The sparse split generator agrees with digit-sum equality through offset 2,048.")
    for s in range(1, 65):
        for j, coefficient in enumerate(coefficients(s)):
            assert (coefficient > 0) == (s <= 2**j and j < s), (s, j)
        if s >= 2:
            first_height = (s-1).bit_length()
            for height in range(first_height, first_height+4):
                assert dyadic_count(height+1, s) > dyadic_count(height, s)
    print("The coefficient support and strict growth agree at offsets through 64.")
    h = 1000
    assert dyadic_count(h, 2) == h and dyadic_count(h, 3) == comb(h,2)
    assert dyadic_count(h, 4) == comb(h+1,3)
    print("Validated offsets two, three and four at skeleton height 1,000.")


if __name__ == '__main__':
    test()
