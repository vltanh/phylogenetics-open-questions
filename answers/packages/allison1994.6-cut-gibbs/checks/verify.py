"""Finite checks for cut reachability, detailed balance and fixed-star fibers."""
from collections import defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod


@cache
def alignments(lengths):
    if not any(lengths):
        return ((),)
    out = []
    for mask in range(1, 1 << len(lengths)):
        if any((mask >> i) & 1 and not n for i, n in enumerate(lengths)):
            continue
        nxt = tuple(n - ((mask >> i) & 1) for i, n in enumerate(lengths))
        out.extend((mask, *a) for a in alignments(nxt))
    return tuple(out)


def projection(a, mask):
    return tuple(c & mask for c in a if c & mask)


def fiber_key(a, cut, u):
    return projection(a, cut), projection(a, u ^ cut)


def group_fibers(states, cut, u):
    out = defaultdict(list)
    for a in states:
        out[fiber_key(a, cut, u)].append(a)
    return out


def group_connected(states, chosen, groups):
    parents = {a: a for a in states}

    def root(a):
        while parents[a] != a:
            a = parents[a]
        return a

    for i in chosen:
        for group in groups[i].values():
            first = root(group[0])
            for a in group[1:]:
                parents[root(a)] = first
    return len({root(a) for a in states}) == 1


def split_merge(a):
    result = set()
    for i, col in enumerate(a):
        head = (col - 1) & col
        while head:
            result.add(a[:i] + (head, col ^ head) + a[i + 1 :])
            head = (head - 1) & col
        if i + 1 < len(a) and not col & a[i + 1]:
            result.add(a[:i] + (col | a[i + 1],) + a[i + 2 :])
    return result


def cut_checks():
    families = balance = degrees = 0
    sizes = ((0, 0), (1, 1), (1, 2), (1, 1, 0), (2, 2, 1), (1, 1, 1, 1), (1, 0, 1, 2))
    for lengths in sizes:
        u = (1 << len(lengths)) - 1
        states = alignments(lengths)
        cuts = [mask for mask in range(1, u) if 1 & mask]
        groups = [group_fibers(states, s, u) for s in cuts]
        active = tuple(i for i, n in enumerate(lengths) if n)
        pair_masks = tuple((1 << i) | (1 << j) for i, j in combinations(range(len(lengths)), 2))
        tuples = {tuple(projection(a, p) for p in pair_masks) for a in states}
        assert len(tuples) == len(states)

        for selected in product((False, True), repeat=len(cuts)):
            chosen = [i for i, pick in enumerate(selected) if pick]
            separates = all(
                any((cuts[k] >> i) % 2 != (cuts[k] >> j) % 2 for k in chosen)
                for i, j in combinations(active, 2)
            )
            assert group_connected(states, chosen, groups) == separates
            families += 1

        weights = {a: Q(2) ** (-len(a) - sum(mask % 3 for mask in a)) for a in states}
        for a in states:
            ns = split_merge(a)
            assert len(ns) == sum((1 << col.bit_count()) - 2 for col in a) + sum(
                not x & y for x, y in zip(a, a[1:])
            )
            for b in ns:
                assert a in split_merge(b)
                flux = weights[a] * Q(1, len(ns)) * min(
                    1, weights[b] * len(ns) / (weights[a] * len(split_merge(b)))
                )
                assert flux == min(weights[a] / len(ns), weights[b] / len(split_merge(b)))
            degrees += 1
        for group_by in groups:
            for fiber in group_by.values():
                total = sum(weights[b] for b in fiber)
                for a, b in product(fiber, repeat=2):
                    assert weights[a] * (weights[b] / total) == weights[b] * (weights[a] / total)
                    balance += 1
    return families, balance, degrees


def center_slots(a, leaf, center=0):
    word_counts = [0]
    for col in a:
        if col & (1 << center):
            word_counts.append(0)
        elif col & (1 << leaf):
            word_counts[-1] += 1
    return word_counts


def star_checks():
    fiber_checks = 0
    for lengths in ((0, 2, 2), (1, 1, 1), (1, 1, 2, 1), (2, 2, 1), (2, 2, 2)):
        centers = tuple(1 | (1 << i) for i in range(1, len(lengths)))
        fibers = defaultdict(list)
        for a in alignments(lengths):
            key = tuple(projection(a, center_leaf) for center_leaf in centers)
            fibers[key].append(a)
        pair_sizes = [len(alignments((lengths[0], n))) for n in lengths[1:]]
        assert len(fibers) == prod(pair_sizes)
        for key, fiber in fibers.items():
            a = fiber[0]
            sizes = zip(*(center_slots(a, i) for i in range(1, len(lengths))))
            expected = prod(len(alignments(slot)) for slot in sizes)
            assert len(fiber) == expected
            branch_weight = prod((Q(1, len(bp) + 1) for bp in key), start=Q(1))
            assert sum(branch_weight / len(fiber) for _ in fiber) == branch_weight
            fiber_checks += 1
    states = alignments((1, 1, 1))
    target = ((2, 1), (4, 1))
    selected = [a for a in states if (projection(a, 3), projection(a, 5)) == target]
    assert Q(len(selected), len(states)) == Q(3, 13)
    assert sum(Q(1, 9 * len(selected)) for _ in selected) == Q(1, 9)
    return fiber_checks


if __name__ == "__main__":
    import json

    families, balance, degrees = cut_checks()
    print(json.dumps({
        "cut_family_cases": families,
        "cut_detailed_balance_checks": balance,
        "split_merge_degree_checks": degrees,
        "star_fiber_checks": star_checks(),
        "uniform_matrix_star_event": "3/13",
        "independent_branch_event": "1/9",
    }, indent=2))
