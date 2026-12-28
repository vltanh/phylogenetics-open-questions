"""Independent uniform-leaf growth and exact balance-score checks."""

from collections import defaultdict
from fractions import Fraction as Q

from verify import ordered_trees, summary


def leaf_paths(tree):
    if tree is None:
        yield ()
    else:
        for direction in (0, 1):
            for path in leaf_paths(tree[direction]):
                yield (direction, *path)


def replace(tree, path, new_tree):
    if not path:
        return new_tree
    if path[0] == 0:
        return replace(tree[0], path[1:], new_tree), tree[1]
    return tree[0], replace(tree[1], path[1:], new_tree)


def clades(tree):
    if tree is not None:
        yield tree
        yield from clades(tree[0])
        yield from clades(tree[1])


def oracle_scores(tree):
    height_total = ordinary = prime = count = weight_total = Q(0)
    for left, right in clades(tree):
        left_paths = list(leaf_paths(left))
        right_paths = list(leaf_paths(right))
        height_total += Q(1, 1 + max(map(len, left_paths + right_paths)))
        smaller, bigger = sorted((len(left_paths), len(right_paths)))
        n = smaller + bigger
        if n >= 4:
            value = 1 - Q(smaller - 1, n // 2 - 1)
            scale = Q(1) if n % 2 else 1 - Q(1, n)
            ordinary += value
            prime += scale * value
            count += 1
            weight_total += scale * (2 if smaller == bigger else 1)
    return height_total, ordinary, prime, count, weight_total


def check_growth():
    law = {None: Q(1)}
    for n in range(1, 9):
        assert sum(law.values()) == 1
        assert set(law) == set(ordered_trees(n))
        next_law = defaultdict(Q)
        for tree, mass in law.items():
            size, height, values, probability = summary(tree)
            assert size == n
            assert height == max(map(len, leaf_paths(tree)))
            assert values == oracle_scores(tree)
            assert probability == mass
            for path in leaf_paths(tree):
                next_law[replace(tree, path, (None, None))] += mass / n
        law = next_law


def check_even_correction():
    for m in range(2, 50):
        finite = sum(Q(1, (2 * k - 1) * (2 * k) * (2 * k + 1)) for k in range(2, m + 1))
        alternating = sum(Q(1 if k % 2 else -1, k) for k in range(1, 2 * m + 1))
        assert finite == alternating - Q(2, 3) + Q(1, 2 * (2 * m + 1))


if __name__ == "__main__":
    check_growth()
    check_even_correction()
    print("Uniform-leaf growth, literal balance scores, and the even-size centering sum agree exactly.")
