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


def main():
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
                inferred = outgroup_partition(n, dict(zip(terms, values)))
                assert len(inferred) <= q
                samples += 1
    print(f"Passed two base cases, 4096 four-taxon unit inputs and {samples} weighted inputs.")


if __name__ == "__main__":
    main()
