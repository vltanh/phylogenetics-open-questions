"""Exact MaxRTC using identical outgroup weights within inferred taxon classes."""

from collections import defaultdict
from itertools import combinations


def transform(values, *, inverse=False):
    """In-place subset zeta transform or Möbius inversion."""
    step = 1
    while step < len(values):
        for lo in range(0, len(values), 2 * step):
            for i in range(lo, lo + step):
                if inverse:
                    values[i + step] -= values[i]
                else:
                    values[i + step] += values[i]
        step *= 2


def outgroup_partition(n, weights):
    """Find a smallest partition compatible with all distinct-label observations."""
    if n == 0:
        return []
    adjacent = [0] * n
    for c, d in combinations(range(n), 2):
        other = [x for x in range(n) if x != c and x != d]
        if any(weights.get((a, b, c), 0) != weights.get((a, b, d), 0)
               for a, b in combinations(other, 2)):
            adjacent[c] |= 1 << d
            adjacent[d] |= 1 << c

    size = 1 << n
    independent = [False] * size
    independent[0] = True
    for s in range(1, size):
        bit = s & -s
        independent[s] = independent[s ^ bit] and not (s & adjacent[bit.bit_length() - 1])
    counts = list(map(int, independent))
    transform(counts)

    # Cover counts allow overlaps. Removing overlaps gives independent color classes.
    coverable = [[s == 0 for s in range(size)]]
    for k in range(1, n + 1):
        covers = [v ** k for v in counts]
        transform(covers, inverse=True)
        coverable.append([v > 0 for v in covers])
        if covers[-1]:
            break
    s = size - 1
    result = []
    for remaining in range(k - 1, -1, -1):
        part = s
        while not (independent[part] and coverable[remaining][s ^ part]):
            part = (part - 1) & s
        result.append(part)
        s ^= part
    return result


def optimal_tree(n, weights):
    """Return (optimal score, rooted binary tree) for a sparse nonnegative table.

    Leaves are integers in range(n). A key (a,b,c) with a<b denotes ab|c.
    Unspecified weights are zero. Internal nodes of the returned tree are pairs.
    """
    if n < 1:
        raise ValueError("the taxon set must be nonempty")
    for (a, b, c), weight in weights.items():
        if not (0 <= a < b < n and 0 <= c < n and c not in (a, b)):
            raise ValueError("expected distinct taxa with the pair in increasing order")
        if not isinstance(weight, int) or weight < 0:
            raise ValueError("weights must be nonnegative integers")

    classes = outgroup_partition(n, weights)
    size = 1 << n
    pair_sums = []
    for group in classes:
        table = [0] * size
        for a, b in combinations(range(n), 2):
            pair = (1 << a) | (1 << b)
            outside = group & ~pair
            if outside:
                c = (outside & -outside).bit_length() - 1
                table[pair] = weights.get((a, b, c), 0)
        transform(table)
        pair_sums.append(table)

    profiles = [tuple((s & group).bit_count() for group in classes) for s in range(size)]
    masks = defaultdict(list)
    for s, profile in enumerate(profiles):
        masks[profile].append(s)
    by_size = defaultdict(list)
    for profile in masks:
        by_size[sum(profile)].append(profile)

    best = [0] * size

    def adjusted(s, other_profile):
        return best[s] + sum(count * table[s] for count, table in zip(other_profile, pair_sums))

    def encoded(profile, other_profile):
        values = [0] * size
        for s in masks[profile]:
            values[s] = 1 << ((n + 1) * adjusted(s, other_profile))
        transform(values)
        return values

    for total in range(2, n + 1):
        for left_size in range(1, total // 2 + 1):
            for u in by_size[left_size]:
                for v in by_size[total - left_size]:
                    if left_size * 2 == total and v < u:
                        continue
                    joined = tuple(a + b for a, b in zip(u, v))
                    if joined not in masks:
                        continue
                    first = encoded(u, v)
                    second = first if u == v else encoded(v, u)
                    product = [a * b for a, b in zip(first, second)]
                    transform(product, inverse=True)
                    for s in masks[joined]:
                        score = (product[s].bit_length() - 1) // (n + 1)
                        best[s] = max(best[s], score)

    def witness(s):
        if s.bit_count() == 1:
            return s.bit_length() - 1
        a = (s - 1) & s
        while a:
            b = s ^ a
            if adjusted(a, profiles[b]) + adjusted(b, profiles[a]) == best[s]:
                return witness(a), witness(b)
            a = (a - 1) & s
        raise AssertionError("no attaining split")

    return best[-1], witness(size - 1)
