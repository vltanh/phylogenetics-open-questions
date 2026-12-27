"""Exact reduced-cycle, gluing and QFM-trace checks for the manuscript."""

from collections import Counter
from itertools import combinations, product
from math import comb


def edge(a, b):
    return tuple(sorted((a, b)))


def quartet(taxa):
    a, b, c, d = taxa
    return tuple(sorted((edge(a, b), edge(c, d))))


def ordered_quartets(order):
    return {quartet(q) for q in combinations(order, 4)}


def cycle_support(n):
    ordinary = tuple(range(2, n))
    return set.union(*map(ordered_quartets, (
        (0, *ordinary, 1), (0, 1, *ordinary), (*ordinary, 0, 1),
    )))


def profile_of_placement(n, left, right, cherry):
    ranks = {x: 3 * (x - 1) for x in range(2, n)}
    ranks.update({0: 3 * left + 1, 1: 3 * right + 2})
    result = set()
    for four in combinations(range(n), 4):
        if cherry and 0 in four and 1 in four:
            result.add(quartet(four))
        else:
            result.add(quartet(sorted(four, key=ranks.__getitem__)))
    return frozenset(result)


def placement_profiles(n):
    placements = {
        profile_of_placement(n, p, q, False)
        for p, q in combinations(range(1, n - 2), 2)
    }
    placements.update(
        profile_of_placement(n, p, p, cherry)
        for p in range(1, n - 2)
        for cherry in (False, True)
    )
    return placements


def trees(n):
    current = [frozenset((i, n) for i in range(3))]
    for leaf in range(3, n):
        node = n + leaf - 2
        following = []
        for tree in current:
            for a, b in tree:
                following.append(tree - {(a, b)} | {edge(a, node), edge(b, node), (leaf, node)})
        current = following
    return current


def splits(tree, leafset):
    for split_edge in tree:
        reached = {split_edge[0]}
        while True:
            before = len(reached)
            for a, b in tree - {split_edge}:
                if a in reached or b in reached:
                    reached.update((a, b))
            if len(reached) == before:
                break
        leaves = reached & leafset
        if 2 <= len(leaves) <= len(leafset) - 2:
            yield leaves


def tree_quartets(tree, leafset):
    sides = tuple(splits(tree, leafset))
    result = set()
    for taxa in combinations(leafset, 4):
        for side in sides:
            left = [x for x in taxa if x in side]
            if len(left) == 2:
                result.add(quartet(left + [x for x in taxa if x not in side]))
                break
    assert len(result) == comb(len(leafset), 4)
    return frozenset(result)


def verify_cycles():
    for n in range(6, 9):
        Q = cycle_support(n)
        fitted = set()
        full_trees = trees(n)
        for tree in full_trees:
            displayed = tree_quartets(tree, set(range(n)))
            if displayed <= Q:
                fitted.add(displayed)
        assert fitted == placement_profiles(n)
        assert len(fitted) == comb(n - 1, 2) - 1
        genetic = ordered_quartets((0, *range(2, n), 1))
        assert profile_of_placement(n, 1, n - 3, False) == genetic
        print(f"cycle {n}: {len(full_trees)} trees, {len(fitted)} maximizers")
    for n in range(6, 15):
        order = (0, *range(2, n), 1)
        support = cycle_support(n)
        rotations = {
            i: frozenset(ordered_quartets(order[i:] + order[:i]))
            for i in range(n)
        }
        allowed = {i for i, profile in rotations.items() if profile <= support}
        assert allowed == ({0, 1, 3, 5} if n == 6 else {0, 1, n - 1})
        assert len(set(rotations.values())) == n
        assert {rotations[i] for i in allowed} == set(rotations.values()) & placement_profiles(n)
        for gap in range(2, n - 3):
            assert profile_of_placement(n, gap, gap, True) not in rotations.values()
        if n == 6:
            assert rotations[3] == profile_of_placement(6, 2, 2, False)
    six = (0, 2, 3, 4, 5, 1)
    cherry = profile_of_placement(6, 2, 2, True)
    assert all(cherry != ordered_quartets(six[i:] + six[:i]) for i in range(6))


def verify_gluing():
    """Glue two six-port templates at their last ordinary port."""
    def on_union(left, right):
        out = set()
        # Global labels 0..4 on one side, 5..9 on the other.
        for q in left:
            tax = [x for pair in q for x in pair]
            if 5 not in tax:
                out.add(q)
            else:
                for r in range(5, 10):
                    out.add(quartet(r if x == 5 else x for x in tax))
        for q in right:
            tax = [x for pair in q for x in pair]
            if 5 not in tax:
                out.add(quartet(x + 5 for x in tax))
            else:
                for r in range(5):
                    out.add(quartet(r if x == 5 else x + 5 for x in tax))
        for l, r in product(combinations(range(5), 2), combinations(range(5, 10), 2)):
            out.add((l, r))
        return frozenset(out)

    support = on_union(cycle_support(6), cycle_support(6))
    glued = {on_union(L, R) for L, R in product(placement_profiles(6), repeat=2)}
    assert len(glued) == 81
    assert all(len(T) == comb(10, 4) and T <= support for T in glued)
    print("two cycles: all 81 gluing choices distinct and full-score")


def rank(profile, left):
    satisfied = violated = 0
    for (ab, cd), multiplicity in profile.items():
        a, b = ab
        c, d = cd
        if sum(t in left for t in (a, b, c, d)) == 2:
            if (a in left) == (b in left):
                satisfied += multiplicity
            else:
                violated += multiplicity
    return satisfied - violated, satisfied


def initialize(profile, oriented):
    sides = {}
    for a, b, c, d in oriented:
        q = (a, b, c, d)
        weights = [f for k, f in profile.items() if any(t not in sides for pair in k for t in pair)]
        assert profile[quartet(q)] == max(weights)
        if not any(t in sides for t in q):
            sides.update({a: 0, b: 0, c: 1, d: 1})
            continue
        for i, t in enumerate(q):
            if t in sides:
                continue
            mate = q[i ^ 1]
            if mate in sides:
                sides[t] = sides[mate]
            else:
                other = next(v for v in (q[i ^ 2], q[i ^ 3]) if v in sides)
                sides[t] = 1 - sides[other]
    assert set(sides) == {t for pairs in profile for pair in pairs for t in pair}
    return {t for t, side in sides.items() if side == 0}


def child_profile(profile, kept, dummy):
    child = Counter()
    for pairs, frequency in profile.items():
        taxa = [t for pair in pairs for t in pair]
        if sum(t in kept for t in taxa) >= 3:
            child[quartet(t if t in kept else dummy for t in taxa)] += frequency
    return child


def eligible(taxa, left, free):
    return {
        t: left ^ {t} for t in free
        if 2 <= len(left ^ {t}) <= len(taxa) - 2
    }


def replay(taxa, profile, initial_left, sequence, expected):
    assert len(expected) == len(sequence)
    visited = [initial_left]
    free = set(taxa)
    for selected, stated_score in zip(sequence, expected):
        choices = eligible(taxa, visited[-1], free)
        assert selected in choices
        assert rank(profile, choices[selected]) == stated_score
        assert stated_score == max(rank(profile, cut) for cut in choices.values())
        visited.append(choices[selected])
        free.remove(selected)
    assert not eligible(taxa, visited[-1], free)
    return max(visited, key=lambda cut: rank(profile, cut)[0])


def verify_qfm():
    root = Counter(cycle_support(6))
    X = set(range(6))
    initial = initialize(root, [(2, 1, 5, 4), (4, 3, 5, 0)])
    assert initial == {1, 2}
    first = replay(X, root, initial, [0, 3, 1, 4, 2, 5],
                   [(0, 9), (1, 6), (1, 9), (0, 6), (-9, 4), (-6, 3)])
    assert first == {0, 1, 2, 3}
    assert replay(X, root, first, [1, 0, 4, 5, 2, 3],
                  [(1, 9), (1, 6), (0, 9), (0, 6), (0, 9), (1, 6)]) == first

    child = child_profile(root, first, 6)
    Y = first | {6}
    initial = initialize(child, [(6, 0, 3, 2), (6, 3, 2, 1)])
    assert initial == {0, 6}
    second = replay(Y, child, initial, [1, 0, 3, 6, 2],
                    [(0, 5), (0, 6), (0, 5), (-8, 1), (-8, 2)])
    assert second == {0, 1, 6}
    assert replay(Y, child, second, [0, 3, 1, 2, 6],
                  [(0, 6), (0, 5), (0, 6), (0, 5), (0, 5)]) == second

    final = child_profile(child, second, 7)
    assert final == Counter({quartet((0, 7, 1, 6)): 4, quartet((0, 1, 6, 7)): 4})
    initial = initialize(final, [(0, 1, 6, 7)])
    assert initial == {0, 1}
    assert replay(second | {7}, final, initial, [], []) == initial
    assert [X - first, Y - second, initial] == [{4, 5}, {2, 3}, {0, 1}]
    print("QFM: recorded published-rule pass and tie decisions yield cherries 01, 23, 45")


if __name__ == "__main__":
    verify_cycles()
    verify_gluing()
    verify_qfm()
