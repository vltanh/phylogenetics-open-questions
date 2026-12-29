"""Independent taxon-triple enumeration, all small hierarchies, and parametric examples."""

import json
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, prod
from random import Random

from branches import (
    branch_profile,
    fenwick_rectangles,
    leaf_order,
    monotone_partition,
    track_rectangles,
)
from triplets import Tree, crossing_moments, ordered_profile, profile


def partitions(labels):
    if not labels:
        yield ()
        return
    a = labels[0]
    for rest in partitions(labels[1:]):
        yield ((a,),) + rest
        for i, block in enumerate(rest):
            yield rest[:i] + ((a,) + block,) + rest[i + 1 :]


@cache
def hierarchies(labels):
    if len(labels) == 1:
        return labels
    return tuple(
        t
        for p in partitions(labels)
        if len(p) > 1
        for t in product(*(hierarchies(block) for block in p))
    )


def make(shape, n):
    children = [[] for _ in range(n)]

    def node(branch):
        if isinstance(branch, int):
            return branch
        sons = [node(c) for c in branch]
        children.append(sons)
        return len(children) - 1

    node(shape)
    return Tree(children, n)


def clusters(tree):
    sets = [frozenset([i]) for i in range(tree.n)]
    for children in tree.children[tree.n :]:
        sets.append(frozenset.union(*(sets[a] for a in children)))
    return sets


def oracle(sets, triple):
    for c in sets:
        meet = c.intersection(triple)
        if len(meet) == 2:
            return tuple(sorted(meet))
    return None


def check(a, b, weights, check_rows=True, order=None):
    first, second = clusters(a), clusters(b)
    expected = [0] * 5
    for triple in combinations(range(a.n), 3):
        x, y = oracle(first, triple), oracle(second, triple)
        if x is not None and y is not None:
            i = int(x != y)
        elif x is not None:
            i = 2
        elif y is not None:
            i = 3
        else:
            i = 4
        expected[i] += prod(weights[x] for x in triple)
    actual, k = profile(a, b, weights)
    assert tuple(expected) == actual, (expected, actual)
    for backend in ("tracks", "fenwick", "auto"):
        stats = {}
        assert branch_profile(a, b, weights, backend, stats) == tuple(expected)
        assert stats["requests"] <= 4 * stats["cells"] <= 4 * a.n
    if a.n <= 3 or a.n >= 9:
        queries = list(product(range(len(first)), range(len(second))))
        powers = [(w, w * w, w * w * w) for w in weights]
        dense = [
            tuple(sum(powers[x][j] for x in first[u] & second[v]) for j in range(3))
            for u, v in queries
        ]
        tracks = monotone_partition(leaf_order(a), b.left, a.n)
        assert track_rectangles(a, b, queries, powers, tracks) == dense
        assert fenwick_rectangles(a, b, queries, powers) == dense
    if order is not None:
        assert ordered_profile(a, b, order, weights) == tuple(expected)
    if check_rows:
        rows = crossing_moments(
            a, b, a.covers_in(b), b.covers_in(a), a.moments(weights)
        )
        dense = {
            (i, j): (
                sum(weights[t] for t in u & v),
                sum(weights[t] ** 2 for t in u & v),
            )
            for i, u in enumerate(first)
            for j, v in enumerate(second)
            if u & v and u - v and v - u
        }
        assert k == len(dense)
        assert dense == {
            (i, j): (w, s) for i, row in enumerate(rows) for j, w, s in row
        }


def random_tree(n, rng):
    parts = list(range(n))
    while len(parts) > 1:
        rng.shuffle(parts)
        degree = rng.randint(2, min(5, len(parts)))
        parts = [tuple(parts[:degree])] + parts[degree:]
    return make(parts[0], n)


def caterpillar(labels):
    tree = labels[-1]
    for a in reversed(labels[:-1]):
        tree = (a, tree)
    return make(tree, len(labels))


def ordered_tree(labels, rng):
    parts = list(labels)
    while len(parts) > 1:
        i = rng.randrange(len(parts) - 1)
        j = rng.randrange(i + 2, min(len(parts), i + 6) + 1)
        sons = parts[i:j]
        rng.shuffle(sons)
        parts[i:j] = [tuple(sons)]
    return make(parts[0], len(labels))


def check_ordered():
    rng = Random(668)
    for n in range(1, 7):
        trees = [make(t, n) for t in hierarchies(tuple(range(n)))]
        trees = [
            t for t in trees if all(max(c) - min(c) + 1 == len(c) for c in clusters(t))
        ]
        for i, a in enumerate(trees):
            for j, b in enumerate(trees):
                w = [((i + 2) * (x + 1) + j) % 7 for x in range(n)]
                if n < 5:
                    w = [Fraction(z, x + 2) for x, z in enumerate(w)]
                check(a, b, w, order=range(n))
    for _ in range(200):
        n = rng.randrange(3, 18)
        labels = rng.sample(range(n), n)
        a, b = ordered_tree(labels, rng), ordered_tree(labels, rng)
        w = [Fraction(rng.randrange(11), rng.randrange(1, 9)) for _ in labels]
        check(a, b, w, order=labels)
    a = make(((0, 1), 2), 3)
    try:
        ordered_profile(a, a, [0, 2, 1])
    except ValueError:
        pass
    else:
        raise AssertionError("An order splitting a clade should be rejected")
    n = 20000
    a = Tree(
        [[] for _ in range(n)] + [[0, 1]] + [[n + i - 2, i] for i in range(2, n)], n
    )
    b = Tree(
        [[] for _ in range(n)]
        + [[n - 1, n - 2]]
        + [[n + i - 2, n - 1 - i] for i in range(2, n)],
        n,
    )
    assert ordered_profile(a, b, range(n)) == (0, comb(n, 3), 0, 0, 0)


def check_ties():
    for n in range(1, 7):
        a = caterpillar(tuple(range(n)))
        padded = caterpillar(tuple(range(n + 1)))
        for keys in product(range(min(3, n)), repeat=n):
            order = tuple(sorted(range(n), key=keys.__getitem__))
            old = profile(a, caterpillar(order))[0][1]
            new = profile(padded, caterpillar(order + (n,)))[0][1]
            assert new - old == sum(x > y for x, y in combinations(keys, 2))


def deep_caterpillar(order):
    n = len(order)
    children = [[] for _ in order]
    last = order[-1]
    for x in reversed(order[:-1]):
        children.append([x, last])
        last = len(children) - 1
    return Tree(children, n)


def check_width():
    for t in (1, 2, 3, 9, 31, 4000):
        x, y, z = (list(range(i * t, (i + 1) * t)) for i in range(3))
        n = 3 * t + 1
        first = deep_caterpillar(x + y + z + [n - 1])
        second = deep_caterpillar(z + y + x + [n - 1])
        stats = {}
        actual = branch_profile(first, second, stats=stats)
        assert stats["tracks"] == 3
        assert stats["requests"] <= 4 * n
        assert branch_profile(first, second, backend="fenwick") == actual
        assert actual == (
            3 * comb(t, 3) + 3 * comb(t, 2),
            comb(n, 3) - 3 * comb(t + 1, 3),
            0,
            0,
            0,
        )
        if t <= 31:
            profile0, k = profile(first, second)
            assert k >= t * t and profile0 == actual
        if t == 1:
            for order in permutations(range(n)):
                try:
                    ordered_profile(first, second, order)
                except ValueError:
                    continue
                raise AssertionError("Incompatible caterpillars accepted")
    rng = Random(441)
    for n in range(3, 22):

        def chain(n=n):
            labels = rng.sample(range(n), n)
            shape = labels.pop()
            while labels:
                shape = (
                    shape,
                    *(labels.pop() for _ in range(rng.randint(1, min(5, len(labels))))),
                )
            return make(shape, n)

        weights = [
            Fraction(rng.randrange(-4, 6), rng.randrange(1, 5)) for _ in range(n)
        ]
        check(chain(), chain(), weights)
        check(chain(), random_tree(n, rng), weights)
    a, b = deep_caterpillar(range(99)), deep_caterpillar(range(98, -1, -1))
    stats = {}
    assert branch_profile(a, b, stats=stats) == (0, comb(99, 3), 0, 0, 0)
    assert stats["tracks"] is None


def check_malformed():
    for n, groups in [
        (0, []),
        (1, [[0]]),
        (2, [[], []]),
        (2, [[], [], [1, 1]]),
        (2, [[], [], [1, 2]]),
        (2, [[], [], [0]]),
        (2, [[], [], [0, 1], [0, 2]]),
    ]:
        try:
            Tree(groups, n)
        except ValueError:
            continue
        raise AssertionError((groups, n))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    check_malformed()
    check_width()
    check_ties()
    check_ordered()
    rng = Random(317)
    counts = {
        "small_hierarchy_pairs": 0,
        "random_weighted_pairs": 0,
        "caterpillar_permutations": 0,
        "central_rearrangements": 0,
    }
    for n in range(1, 6):
        trees = [make(shape, n) for shape in hierarchies(tuple(range(n)))]
        for i, a in enumerate(trees):
            for j, b in enumerate(trees):
                weights = [((i + 2) * (x + 1) + j) % 7 for x in range(n)]
                check(a, b, weights)
                counts["small_hierarchy_pairs"] += 1
    for _ in range(450):
        n = rng.randrange(6, 21)
        check(
            random_tree(n, rng),
            random_tree(n, rng),
            [rng.randrange(12) for _ in range(n)],
        )
        counts["random_weighted_pairs"] += 1
    for n in range(2, 8):
        a = caterpillar(tuple(range(n)))
        padded = caterpillar(tuple(range(n + 1)))
        for pi in permutations(range(n)):
            b = caterpillar(pi)
            h = caterpillar(pi + (n,))
            d = profile(a, b)[0][1]
            e = profile(padded, h)[0][1]
            assert e - d == sum(i > j for i, j in combinations(pi, 2))
            counts["caterpillar_permutations"] += 1
    for s in range(1, 42):

        def block(offset, s=s):
            group = tuple(range(offset, offset + s))
            return group[0] if s == 1 else group

        x, y, z = (block(i * s) for i in range(3))
        a, b = make(((x, y), z), 3 * s), make((x, (y, z)), 3 * s)
        quantities, k = profile(a, b)
        assert k == 1 and quantities[1] == s**3 and quantities[2:4] == (0, 0)
        counts["central_rearrangements"] += 1
    print(json.dumps(counts, sort_keys=True, indent=2))
