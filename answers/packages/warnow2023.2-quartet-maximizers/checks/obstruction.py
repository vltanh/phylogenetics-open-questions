"""Check the universal QFM obstruction for the eight-cycle on eleven leaves."""

from collections import Counter
from itertools import combinations

from verify import child_profile, edge, eligible, rank, splits, tree_quartets


PORTS = ({0}, {2, 3}, {4}, {5}, {6}, {7, 8}, {9, 10}, {1})
TAXA = set(range(11))
KEPT = set(range(7))
DUMMY = 11


def mask(side):
    return sum(1 << t for t in side)


def cycle_deletions():
    """Delete the edge immediately before each port and suppress its endpoints."""
    assert set().union(*PORTS) == TAXA and sum(map(len, PORTS)) == len(TAXA)
    vertices = [len(TAXA) + i for i in range(len(PORTS))]
    network = {edge(vertices[i - 1], v) for i, v in enumerate(vertices)}
    for i, block in enumerate(PORTS):
        assert len(block) in (1, 2)
        attachment = vertices[i]
        if len(block) == 2:
            attachment = len(TAXA) + len(PORTS) + i
            network.add(edge(vertices[i], attachment))
        network.update(edge(attachment, t) for t in block)

    trees = []
    for i, v in enumerate(vertices):
        u = vertices[i - 1]
        tree = network - {edge(u, v)}
        for endpoint in (u, v):
            a, b = [t for e in tree if endpoint in e for t in e if t != endpoint]
            tree -= {edge(a, endpoint), edge(b, endpoint)}
            tree.add(edge(a, b))
        degrees = Counter(t for e in tree for t in e)
        assert {t for t in degrees if degrees[t] == 1} == TAXA
        assert Counter(degrees.values()) == {1: len(TAXA), 3: len(TAXA) - 2}
        trees.append(tree)
    return trees


def score(profile, side):
    return rank(profile, side)[0]


def best_moves(profile, side, unlocked):
    moves = eligible(TAXA, side, unlocked)
    values = {t: score(profile, moved) for t, moved in moves.items()}
    best = max(values.values())
    # Include all primary ties, even those removed by the secondary criterion.
    return best, {t: moves[t] for t in moves if values[t] == best}


def check_root(profile, cuts):
    exceptions = {
        3: (3, -8, 31),
        96: (-3, -3, 6),
        384: (36, 34, 82),
        511: (36, 34, 82),
    }
    candidates = set.union(*cuts)
    assert candidates == {3, 12, 13, 15, 28, 29, 31, 48, 60, 61, 63, 96,
                          112, 124, 125, 127, 384, 448, 480, 496, 508, 509, 511}
    for a in sorted(candidates - {mask(KEPT)}):
        left = {t for t in TAXA if (a >> t) & 1}
        for side in (left, TAXA - left):
            initial = score(profile, side)
            first, moves = best_moves(profile, side, TAXA)
            if a not in exceptions:
                assert first > initial
                continue
            for t, moved in moves.items():
                second, _ = best_moves(profile, moved, TAXA - {t})
                assert (initial, first, second) == exceptions[a]
                assert second > initial
    assert score(profile, KEPT) == 82 == max(
        score(profile, set(A))
        for k in range(2, len(TAXA) - 1) for A in combinations(TAXA, k)
    )
    survivors = [i for i, sides in enumerate(cuts) if mask(KEPT) in sides]
    assert survivors == [5, 7]
    return survivors


def check_child(profile, trees, survivors):
    weighted = child_profile(profile, KEPT, DUMMY)
    distinct = Counter(weighted.keys())
    assert Counter(weighted.values()) == {1: 58, 4: 58}
    for q, multiplicity in weighted.items():
        assert multiplicity == (4 if any(DUMMY in pair for pair in q) else 1)

    # An external representative plays the role of the dummy in the target tree.
    candidates = set()
    for i in survivors:
        for x in TAXA - KEPT:
            leaves = KEPT | {x}
            sides = {mask(leaves - A if x in A else A) for A in splits(trees[i], leaves)}
            assert len(sides) == len(leaves) - 3
            candidates.update(sides)
    improving = {3: DUMMY, 12: 4, 15: 1, 31: 1, 63: 1,
                 96: DUMMY, 112: 4, 124: 6, 125: 0}
    assert candidates == set(improving)
    taxa = KEPT | {DUMMY}
    for a, t in improving.items():
        left = {x for x in KEPT if (a >> x) & 1}
        for side in (left, taxa - left):
            moved = eligible(taxa, side, taxa)[t]
            gain_one = score(distinct, moved) - score(distinct, side)
            gain_four = score(weighted, moved) - score(weighted, side)
            assert gain_four >= gain_one > 0


def check_obstruction():
    trees = cycle_deletions()
    # The contact and its neighboring cycle edges give the WERN histories.
    support = set.union(*(set(tree_quartets(trees[i], TAXA)) for i in (0, 1, -1)))
    assert len(support) == 489
    profile = Counter(support)
    cuts = [{min(mask(A), mask(TAXA - A)) for A in splits(tree, TAXA)} for tree in trees]
    assert all(len(sides) == len(TAXA) - 3 for sides in cuts)
    survivors = check_root(profile, cuts)
    check_child(profile, trees, survivors)
    print("Every cycle deletion fails the root or child test under either weighting.")


if __name__ == "__main__":
    check_obstruction()
