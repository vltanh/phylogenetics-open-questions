"""Compare optimum and witness to every rooted binary tree on small leaf sets."""

from functools import cache
from itertools import combinations, product
from random import Random

from optimize import optimal_tree, outgroup_partition


@cache
def trees(s):
    if s.bit_count() == 1:
        return (s.bit_length() - 1,)
    result = []
    a = (s - 1) & s
    while a:
        if a & (s & -s):
            result.extend(product(trees(a), trees(s ^ a)))
        a = (a - 1) & s
    return tuple(result)


@cache
def clusters(tree):
    if isinstance(tree, int):
        return (1 << tree,)
    a, b = map(clusters, tree)
    return a + b + (a[-1] | b[-1],)


def cells(n):
    return [(a, b, c) for a, b in combinations(range(n), 2)
            for c in range(n) if c not in (a, b)]


def displayed(tree, cell):
    a, b, c = cell
    pair = (1 << a) | (1 << b)
    return any(s & pair == pair and not s & (1 << c) for s in clusters(tree))


@cache
def profiles(n):
    terms = cells(n)
    return [tuple(i for i, cell in enumerate(terms) if displayed(tree, cell))
            for tree in trees((1 << n) - 1)]


def check(n, values):
    terms = cells(n)
    table = {cell: v for cell, v in zip(terms, values) if v}
    expected = max(sum(values[i] for i in p) for p in profiles(n))
    score, tree = optimal_tree(n, table)
    leaf_masks = sorted(s for s in clusters(tree) if s.bit_count() == 1)
    assert leaf_masks == [1 << i for i in range(n)]
    assert score == expected == sum(v for cell, v in table.items() if displayed(tree, cell))


@cache
def set_partitions(n):
    if n == 0:
        return ((),)
    result = []
    for earlier in set_partitions(n - 1):
        result.append((*earlier, (n - 1,)))
        for i, group in enumerate(earlier):
            result.append((*earlier[:i], (*group, n - 1), *earlier[i + 1:]))
    return tuple(result)


def compatible(n, weights, partition):
    return all(
        len({weights.get((a, b, c), 0) for c in group if c != a and c != b}) <= 1
        for group in partition for a, b in combinations(range(n), 2)
    )


def check_partition(n, weights):
    masks = outgroup_partition(n, weights)
    groups = [tuple(i for i in range(n) if mask & (1 << i)) for mask in masks]
    assert all(groups) and sorted(i for group in groups for i in group) == list(range(n))
    assert compatible(n, weights, groups)
    assert len(groups) == min(len(p) for p in set_partitions(n) if compatible(n, weights, p))


def check_withdrawn_identity():
    # In arXiv:0901.3299v1, the crossing factor in (14) can depend on X.
    s, ab, ad, c = 15, 3, 9, 4
    support = (ab, ad)
    alpha = 2 ** s.bit_count() + 1
    desired = sum(not (a & b) and (a | b) == s for a, b in product(support, repeat=2))
    transformed = 0
    for x in range(s + 1):
        for a, b in product(support, repeat=2):
            if (a | b) & ~x:
                continue
            crossed = a & ab == ab and not (a & c) and bool(x & c)
            transformed += (-1) ** (s ^ x).bit_count() * (alpha if crossed else 1)
    assert desired == 0 and transformed == alpha - 1


def main():
    check_partition(0, {})
    check_withdrawn_identity()
    check(1, [])
    check(2, [])
    for bits in product(range(2), repeat=12):
        check(4, bits)
    rng = Random(1403)
    samples = 0
    for n in (3, 5, 6):
        for q in (1, 2, n):
            for _ in range(8):
                types = [x % q for x in range(n)]
                rng.shuffle(types)
                p = {(a, b, t): rng.randrange(5) for a, b in combinations(range(n), 2)
                     for t in range(q)}
                terms = cells(n)
                values = [p[a, b, types[c]] for a, b, c in terms]
                check(n, values)
                check_partition(n, dict(zip(terms, values)))
                samples += 1
    print(f"Verified the base cases, 4096 unit inputs, {samples} weighted inputs, "
          "minimum class partitions, and the withdrawn transform counterexample.")


if __name__ == "__main__":
    main()
