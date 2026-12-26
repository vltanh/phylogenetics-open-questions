"""Independent exact subset optimization and height-profile spectrum checks.

Default: all tree shapes through 10 leaves against the subset optimizer; all
shapes through 15 leaves against the profile characterization. No dependencies.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache
from math import comb, factorial
from fractions import Fraction
from moments import raw_moments, split_law
from distribution import pda_counts


@cache
def shapes(n):
    if n == 1:
        return (None,)
    result = []
    for a in range(1, n // 2 + 1):
        for i, left in enumerate(shapes(a)):
            right_shapes = shapes(n - a)
            for right in right_shapes[i if a == n-a else 0:]:
                result.append((left, right))
    return tuple(result)


def summarize(tree):
    """Arbitrary canonical labeling, gene clade masks, and internal heights."""
    masks, heights = [], Counter()
    index = 0

    def visit(node):
        nonlocal index
        if node is None:
            index += 1
            return 1 << (index - 1), 0
        a, h = visit(node[0])
        b, k = visit(node[1])
        level = 1 + max(h, k)
        heights[level] += 1
        masks.append(a | b)
        return a | b, level

    _, height = visit(tree)
    return masks, tuple(heights[h] for h in range(1, height + 1))


def subset_optimum(clades):
    """Full maximization over all labeled species trees, via unordered splits."""
    full = clades[-1]
    dp = [0] * (full + 1)
    for s in range(1, full + 1):
        if s.bit_count() < 2:
            continue
        weight = s.bit_count()-1-sum(c & s == c for c in clades)
        eligible = s ^ (s & -s)
        a, best = eligible, 0
        while a:
            best = max(best, dp[a] + dp[s ^ a])
            a = (a - 1) & eligible
        dp[s] = best + weight
    return dp[full]


def profiles(remaining, cap):
    if remaining == 0:
        yield ()
        return
    for k in range(1, min(cap, (remaining + 1) // 2) + 1):
        for tail in profiles(remaining - k, k):
            yield (k,) + tail


def greedy(remaining, cap):
    widths = []
    while remaining:
        k = min(cap, (remaining + 1) // 2)
        widths.append(k)
        remaining -= k
    return tuple(widths)


def penalty(widths):
    return sum(comb(k, 2) for k in widths)


@cache
def plane_embeddings(tree):
    if tree is None:
        return 1
    a, b = tree
    return (1 if a == b else 2) * plane_embeddings(a) * plane_embeddings(b)


@cache
def yule_shape(tree):
    """Size and probability of an unordered Yule shape from its two children."""
    if tree is None:
        return 1, Fraction(1)
    a, b = tree
    n1, pa = yule_shape(a)
    n2, pb = yule_shape(b)
    return n1+n2, pa*pb*(1 if a == b else 2)/(n1+n2-1)


def check_moments(n, counts):
    yule_law = Counter()
    for gene in shapes(n):
        _, widths = summarize(gene)
        d = comb(n-1, 2)-penalty(widths)
        yule_law[d] += yule_shape(gene)[1]
    assert sum(yule_law.values()) == 1
    pda_law = Counter()
    total = sum(counts.values())
    for (_, d), count in counts.items():
        pda_law[d] += Fraction(count, total)
    for name, law in (("PDA", pda_law), ("Yule", yule_law)):
        expected = [sum(p*d**j for d, p in law.items()) for j in range(4)]
        assert raw_moments(n, 3, split_law(name)) == expected


def check(n, exact):
    expected = defaultdict(set)
    oriented = Counter()
    for gene in shapes(n):
        masks, widths = summarize(gene)
        expected[widths[0]].add(widths)
        oriented[widths[0], comb(n-1, 2)-penalty(widths)] += plane_embeddings(gene)
        if exact:
            assert subset_optimum(masks) == comb(n-1, 2) - penalty(widths)
    counts = pda_counts(n)
    if n <= 10:
        check_moments(n, counts)
    assert counts.keys() == oriented.keys()
    assert all(counts[key] * 2**(n-1) == w * factorial(n) for key, w in oriented.items())
    actual = set(profiles(n-1, n//2))
    assert actual == set().union(*expected.values())
    for c, bucket in expected.items():
        high = max(map(penalty, bucket))
        assert [w for w in bucket if penalty(w) == high] == [greedy(n-1, c)]
        assert min(map(penalty, bucket)) == comb(c, 2)
    print(f"n={n}: {len(shapes(n))} shapes, {len(actual)} profiles"
          + (", all diameters checked by subset optimization" if exact else ""))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--shapes", type=int, default=15)
    parser.add_argument("--exact", type=int, default=10)
    args = parser.parse_args()
    for size in range(2, max(args.shapes, args.exact)+1):
        check(size, size <= args.exact)
