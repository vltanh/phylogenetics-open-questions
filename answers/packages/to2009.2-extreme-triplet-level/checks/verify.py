"""Reproduce the five-taxon separation and check the canonical algorithm."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product

from solve import (
    Network, all_networks, expand, find_run, graft, insert_above, ladder,
    limit, reduce_runs, side_pair, sides, sn_hierarchy, solve, solve_reflective,
    trial, triplet, triplets_for_tree, universal,
)


EXACT = Network(11, frozenset(range(5)),
                ((7, 1), (6, 7), (8, 2), (5, 3), (5, 9), (9, 6),
                 (10, 0), (9, 10), (11, 5), (11, 12), (6, 12), (12, 8),
                 (7, 13), (13, 10), (8, 14), (14, 4), (13, 14)))
CONTAIN = Network(5, frozenset(range(5)),
                  ((5, 6), (6, 7), (7, 8), (5, 9), (8, 9), (7, 10),
                   (9, 11), (10, 12), (11, 12), (10, 0), (8, 1), (11, 2),
                   (6, 3), (12, 4)))
MASKS = (5, 1, 7, 3, 6, 3, 3, 6, 3, 6)


def given_profile():
    return frozenset(triple for mask, (a, b, c) in zip(MASKS, combinations(range(5), 3))
                     for i, triple in enumerate(((a, b, c), (a, c, b), (b, c, a)))
                     if mask >> i & 1)


def displayed_by_paths(network):
    successors = {u: [] for u in network.ancestors()}
    for u, v in network.arcs:
        successors[u].append(v)

    def paths(u, v):
        if u == v:
            yield frozenset({u})
        else:
            for nxt in successors[u]:
                for rest in paths(nxt, v):
                    yield rest | {u}

    def present(a, b, c):
        for v in successors.keys() - network.leaves:
            for u in successors.keys() - network.leaves - {v}:
                for pa in paths(v, a):
                    for pb in paths(v, b):
                        if pa & pb != {v}:
                            continue
                        for stem in paths(u, v):
                            if stem & (pa | pb) != {v}:
                                continue
                            for singleton in paths(u, c):
                                if singleton & (pa | pb | stem) == {u}:
                                    return True
        return False

    return frozenset(triplet(a, b, c) for a, b in combinations(sorted(network.leaves), 2)
                     for c in network.leaves - {a, b} if present(a, b, c))


def test_gap():
    profile = given_profile()
    assert {frozenset(t) for t in profile} == {frozenset(t) for t in combinations(range(5), 3)}
    assert set(sn_hierarchy(range(5), profile)) == {frozenset({i}) for i in range(5)} | {EXACT.leaves}
    assert len([t for t in profile if set(t) == {0, 1, 4}]) == 3
    for network, level in [(EXACT, 3), (CONTAIN, 2)]:
        network.check()
        assert network.level() == level
    assert EXACT.displayed() == displayed_by_paths(EXACT) == profile
    assert CONTAIN.displayed() == displayed_by_paths(CONTAIN) == profile | {(1, 2, 4)}


@lru_cache(None)
def rooted_trees(taxa):
    if len(taxa) == 1:
        return taxa
    return tuple((t, u) for k in range(len(taxa) - 1)
                 for tail in combinations(taxa[1:], k)
                 for t in rooted_trees((taxa[0], *tail))
                 for u in rooted_trees(tuple(v for v in taxa[1:] if v not in tail)))


def tree_as_network(tree, leaves):
    arcs = []
    fresh = max(leaves) + 1

    def fill(subtree):
        nonlocal fresh
        if isinstance(subtree, int):
            return subtree
        here = fresh
        fresh += 1
        arcs.extend((here, fill(child)) for child in subtree)
        return here

    return Network(fill(tree), frozenset(leaves), tuple(arcs))


def clades(tree):
    if isinstance(tree, int):
        yield frozenset({tree})
    else:
        yield leaves_of(tree)
        for branch in tree:
            yield from clades(branch)


def leaves_of(tree):
    return frozenset({tree}) if isinstance(tree, int) else leaves_of(tree[0]) | leaves_of(tree[1])


def restriction(tree, retain):
    if isinstance(tree, int):
        return tree if tree in retain else None
    a, b = (restriction(child, retain) for child in tree)
    if a is None:
        return b
    if b is None:
        return a
    return tuple(sorted((a, b), key=repr))


def moved_sets(first, second):
    taxa = leaves_of(first)
    return {part for part in set(clades(first)) & set(clades(second)) if part != taxa
            and restriction(first, part) == restriction(second, part)
            and restriction(first, taxa - part) == restriction(second, taxa - part)}


def verify_switching_square():
    profile = given_profile()
    trees = rooted_trees(tuple(range(5)))
    assert len(trees) == 105
    candidates = [(tree, data) for tree in trees
                  if (data := tree_as_network(tree, range(5)).displayed()) <= profile]
    assert len(candidates) == 11
    moves = {(i, j): moved_sets(a, b) for i, (a, _) in enumerate(candidates)
             for j, (b, _) in enumerate(candidates)}
    squares = []
    for a, b, c, d in product(range(len(candidates)), repeat=4):
        if any(not moves[u, v] for u, v in ((a, b), (b, c), (c, d), (d, a))):
            continue
        if frozenset().union(*(candidates[i][1] for i in (a, b, c, d))) != profile:
            continue
        squares.append((a, b, c, d))
        for left, right in [(moves[a, b], moves[c, d]), (moves[b, c], moves[d, a])]:
            for part in left & right:
                assert restriction(candidates[a][0], part) != restriction(candidates[c][0], part)
    assert len(squares) == 12
    representatives = {min(t[i:] + t[:i] for t in (s, s[::-1]) for i in range(4))
                       for s in squares}
    assert representatives == {(0, 1, 0, 10), (0, 1, 8, 10)}
    print("105 trees, 11 contained profiles and 12 switching squares checked")


def exhaust_gap():
    profile = given_profile()
    leaf_triples = tuple(combinations(range(5), 3))
    expected_counts = [180, 10470, 931410]
    counts = []
    for r in range(3):
        total = 0
        for net in all_networks(5, r):
            total += 1
            seen = set()
            for parent in net.switchings():
                found = set(triplets_for_tree(parent, net.leaves, leaf_triples))
                if not found <= profile:
                    break
                seen.update(found)
            else:
                assert seen != profile
        counts.append(total)
        print(f"r={r}: {total:,} ordered binary networks checked", flush=True)
    assert counts == expected_counts


def test_canonical():
    ids = frozenset(range(3))
    a, b, c = tuple(universal(3).displayed())
    for mask in range(1, 8):
        sub = frozenset(t for k, t in enumerate((a, b, c)) if mask >> k & 1)
        optimum = solve(ids, sub)
        assert solve_reflective(ids, sub).displayed() == sub
        optimum.check()
        assert optimum.level() == mask.bit_count() - 1
        assert optimum.displayed() == sub

    def two_block_network(a, b):
        if b - a == 1:
            return Network(a, frozenset({a}), ())
        middle = (a + b) // 2
        return graft(universal(2), [two_block_network(a, middle), two_block_network(middle, b)])

    large = graft(universal(3), [two_block_network(a, a + 8) for a in (0, 8, 16)])
    data = large.displayed()
    hierarchy = sn_hierarchy(large.leaves, data)
    assert max(map(len, hierarchy.values())) == 3
    found = solve(large.leaves, data)
    found.check()
    assert found.displayed() == data
    assert found.level() == 2


def test_placement():
    count = 0
    for n in range(2, 5):
        for tree in all_networks(n, 0):
            mobile, fork = 2 * n - 1, 2 * n
            placements = []
            for a, b in (*tree.arcs, (-1, tree.root)):
                replaced = tuple(e for e in tree.arcs if e != (a, b))
                inserted = ((fork, b), (fork, mobile)) + (((a, fork),) if a >= 0 else ())
                placements.append(Network(tree.root if a >= 0 else fork,
                                          tree.leaves | {mobile}, replaced + inserted).displayed())
            allowed = {a | b for a, b in combinations_with_replacement(placements, 2)}
            for subset in range(1, 1 << len(placements)):
                profile = frozenset().union(*(s for k, s in enumerate(placements) if subset >> k & 1))
                if any(profile <= bound for bound in allowed):
                    assert profile in allowed
                count += 1
    print(f"{count:,} attachment subsets checked")


def test_reflective():
    for leaves, data in [([], set()), (range(4), {(0, 1, 2)}),
                         (range(4), {(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 3, 2)})]:
        for solver in (solve, solve_reflective):
            try:
                solver(leaves, data)
            except ValueError:
                continue
            raise AssertionError("an invalid or nonuniform input was accepted")
    singleton = solve_reflective([9], [])
    singleton.check()
    assert singleton.leaves == {9} and singleton.level() == 0
    assert list(all_networks(1, 0)) == [universal(1)]
    for n in range(1, 8):
        net = universal(n)
        net.check()
        assert len(net.displayed()) == n * (n - 1) * (n - 2) // 2
        assert sum(len(p) == 2 for p in net.ancestors().values()) <= n - 1

    minima = {}
    for r in (0, 1):
        for net in all_networks(4, r):
            minima.setdefault(net.displayed(), r)
    for required, level in minima.items():
        result = solve_reflective(range(4), required)
        result.check()
        assert result.level() == level
        assert displayed_by_paths(result) == result.displayed() == required

    # A tree graft preserves the local separation with arbitrary taxon names.
    planted = [tree_as_network((i, (i + 7, i + 15)), (i, i + 7, i + 15))
               for i in range(5)]
    exact, cheaper = (graft(top, planted) for top in (EXACT, CONTAIN))
    for n, k in ((exact, 3), (cheaper, 2)):
        n.check()
        assert n.level() == k
    assert exact.displayed() < cheaper.displayed()
    assert not trial(5, given_profile(), 1)
    print("Reflective profiles, degree identities and tree substitutions passed.")


def test_runs():
    n = 23
    net = ladder(range(n - 1), n - 1)
    data = net.displayed()
    active, reduced, paths = reduce_runs(net.leaves, data, 1)
    assert len(active) == sides(1) + 2
    assert len(paths) > 1 and all(len(p) == sides(1) + 2 for p in paths)
    assert reduced == frozenset(t for t in data if set(t) <= active)
    assert not find_run(active, reduced, 1)
    for found in (trial(n, data, 1), solve_reflective(net.leaves, data)):
        found.check()
        assert found.leaves == net.leaves and found.level() == 1
        assert found.displayed() == data

    # A second reticulation breaks the first side, forcing a nontrivial relabelling.
    path = find_run(net.leaves, data, 2)
    assert path == tuple(range(sides(2) + 2))
    base = ladder(range(1, n - 1), n - 1)
    p = base.ancestors()[1][0]
    q = base.ancestors()[2][0]
    hybrid = base.ancestors()[n - 1][0]
    u = max(base.ancestors()) + 1
    t = u + 1
    edges = tuple(e for e in base.arcs if e not in {(base.root, hybrid), (p, q)})
    witness = Network(base.root, base.leaves,
                      edges + ((base.root, t), (t, hybrid), (p, u), (u, t), (u, q)))
    witness.check()
    assert base.displayed() <= witness.displayed()
    assert side_pair(witness, path) == (2, 3)
    restored = expand(witness, [path])
    restored.check()
    assert restored.leaves == net.leaves and data <= restored.displayed()
    assert restored.level() <= 2
    assert sum(len(ps) == 2 for ps in restored.ancestors().values()) == 2

    root_case = insert_above(universal(2), 0, 3)
    root_case.check()
    assert root_case.displayed() == {(0, 1, 3)}
    assert limit(1) == 9360
    print("Run reduction, relabelling, expansion and root insertion passed.")


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--exhaustive", action="store_true")
    args = parser.parse_args()
    test_gap()
    verify_switching_square()
    test_canonical()
    test_placement()
    test_reflective()
    test_runs()
    if args.exhaustive:
        constructed = solve_reflective(range(5), given_profile())
        constructed.check()
        assert constructed.level() == 2
        assert given_profile() < displayed_by_paths(constructed)
        exhaust_gap()
    print("Witnesses and canonical minimum-level checks passed.")
