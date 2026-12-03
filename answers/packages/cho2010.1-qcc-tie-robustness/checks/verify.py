"""Exact quartet-count implementations and metric witnesses."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from random import Random


def pair(a, b):
    return tuple(sorted((a, b)))


def partitions(a, b, c, d):
    return ((pair(a, b), pair(c, d)),
            (pair(a, c), pair(b, d)),
            (pair(a, d), pair(b, c)))


def winners(distances, four):
    splits = partitions(*four)
    costs = [distances[left] + distances[right] for left, right in splits]
    best = min(costs)
    return {split for split, cost in zip(splits, costs) if cost == best}


def add_votes(table, distances, fours, sign, keep=None):
    for four in fours:
        for split in winners(distances, four):
            for candidate in split:
                if keep is None or all(v in keep for v in candidate):
                    table[candidate] += sign


def all_votes(distances, labels):
    counts = Counter()
    add_votes(counts, distances, combinations(labels, 4), 1)
    return counts


def q_table(distances, labels):
    sums = {a: sum(distances[pair(a, b)] for b in labels if a != b) for a in labels}
    return {(a, b): (len(labels) - 2) * distances[a, b] - sums[a] - sums[b]
            for a, b in combinations(labels, 2)}


def reconstruct(distances, n, mode):
    """Return deterministic joins, using direct or incremental QCC or standard NJ."""
    distances = distances.copy()
    labels = list(range(n))
    clusters = {i: frozenset({i}) for i in labels}
    if mode == "incremental":
        counts = all_votes(distances, labels)
    joins = []
    for new in range(n, 2 * n - 3):
        if mode == "direct":
            counts = all_votes(distances, labels)
        q = q_table(distances, labels)
        if mode == "nj":
            a, b = min(q, key=lambda ij: (q[ij], ij))
        else:
            a, b = min(q, key=lambda ij: (-counts[ij], q[ij], ij))
        remaining = [i for i in labels if i not in (a, b)]
        if mode == "incremental":
            kept = set(remaining)
            add_votes(counts, distances,
                      ((a, *triple) for triple in combinations(
                          [i for i in labels if i != a], 3)), -1, kept)
            add_votes(counts, distances,
                      ((b, *triple) for triple in combinations(remaining, 3)), -1, kept)
            for i in labels:
                if i != a:
                    counts.pop(pair(i, a), None)
                if i != b:
                    counts.pop(pair(i, b), None)
        for z in remaining:
            distances[pair(new, z)] = (
                distances[pair(a, z)] + distances[pair(b, z)] - distances[a, b]
            ) / 2
        if mode == "incremental":
            add_votes(counts, distances,
                      ((new, *triple) for triple in combinations(remaining, 3)), 1)
        for i in labels:
            if i != a:
                distances.pop(pair(i, a), None)
            if i != b:
                distances.pop(pair(i, b), None)
        clusters[new] = clusters[a] | clusters[b]
        joins.append(clusters[new])
        labels = remaining + [new]
    return joins


def topology(joins, n):
    full = frozenset(range(n))
    return {frozenset({clade, full - clade}) for clade in joins}


def displayed(four, tree_splits):
    for split in partitions(*four):
        for left in tree_splits:
            u, v = split
            if (set(u) <= left and not set(v) & left
                    or set(v) <= left and not set(u) & left):
                return split
    raise ValueError(f"Unresolved quartet {four}")


def family(r, perturbation):
    left = list(range(r))
    right = list(range(r, 2 * r))
    x, y = 2 * r, 2 * r + 1
    distances = {}
    for i, j in combinations(range(2 * r + 2), 2):
        if j < r or r <= i < j < 2 * r:
            distances[i, j] = Q(2) ** (j % r - r + 1)
        elif (i, j) == (x, y):
            distances[i, j] = 8 + perturbation
        elif i in left and j == y or i in right and j == x:
            distances[i, j] = Q(14)
        else:
            distances[i, j] = Q(8)
    splits = [frozenset(side[:i]) for side in (left, right) for i in range(2, r + 1)]
    splits.append(frozenset(left + [x]))
    return distances, splits


def verify_family():
    comparisons = 0
    for r in range(3, 14):
        n = 2 * r + 2
        for perturbation in (-Q(1, 2), Q(0), Q(1, 2)):
            d, target = family(r, perturbation)
            wrong = tied = 0
            for four in combinations(range(n), 4):
                calls = winners(d, four)
                true = displayed(four, target)
                wrong += true not in calls
                tied += len(calls) > 1
                comparisons += 1
            assert wrong == (r * r if perturbation < 0 else 0)
            assert tied == (r * r if perturbation == 0 else 0)
            result = reconstruct(d, n, "incremental")
            assert result == reconstruct(d, n, "direct")
            nj = reconstruct(d, n, "nj")
            assert topology(nj, n) != topology(target, n)
            assert (topology(result, n) == topology(target, n)) == (perturbation > 0)
    return comparisons


def verify_guard():
    groups = [{0, 1}, {2, 3}, {4, 5}, {6, 7}]
    splits = groups + [groups[0] | groups[1]]
    labels = range(8)
    distances = {
        (i, j): Q(20 + sum((i in side) != (j in side) for side in splits))
        for i, j in combinations(labels, 2)
    }
    distances[0, 4] -= 1
    distances[2, 6] -= 1
    all_four = list(combinations(labels, 4))
    assert sum(len(winners(distances, four)) > 1 for four in all_four) == 1
    assert all(displayed(four, splits) in winners(distances, four) for four in all_four)
    assert topology(reconstruct(distances, 8, "incremental"), 8) == topology(
        map(frozenset, splits), 8
    )
    return len(all_four)


def verify_implementations():
    rng = Random(710)
    examples = 0
    for n in range(4, 12):
        for _ in range(20):
            distances = {(a, b): Q(rng.randrange(8)) for a, b in combinations(range(n), 2)}
            assert reconstruct(distances, n, "incremental") == reconstruct(distances, n, "direct")
            examples += 1
    return examples


if __name__ == "__main__":
    print(f"Checked {verify_family()} quartet comparisons in the failure family, "
          f"{verify_guard()} in the harmless-tie fixture, and "
          f"{verify_implementations()} matrices against direct QCC.")
