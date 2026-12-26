"""Check the recognition witnesses and the exhaustive bounded result."""

from argparse import ArgumentParser
from itertools import combinations, permutations, product

from enumerate_networks import Network, search


FIVE = Network(5, (
    (-1, -2), (-1, -3), (-2, 1), (-2, -4), (-3, -4), (-3, -5),
    (-4, -7), (-5, 0), (-5, -6), (-6, 3), (-6, -8), (-7, 2),
    (-7, -8), (-8, 4),
))

SEVEN = Network(7, (
    (-1, -3), (-1, -8), (-2, 1), (-2, -5), (-3, -4), (-3, -7),
    (-4, 3), (-4, -6), (-5, 2), (-5, -6), (-6, -11), (-7, 0),
    (-7, -9), (-8, -2), (-8, -9), (-9, -10), (-10, 5), (-10, -12),
    (-11, 4), (-11, -12), (-12, 6),
))

EXPECTED = {
    2: (1, 0), 3: (2, 0), 4: (6, 0), 5: (23, 3), 6: (111, 29),
    7: (629, 254), 8: (4121, 2194), 9: (30347, 19491), 10: (247235, 181025),
}


def triples_by_ancestor_paths(net):
    """Independent exact check, using common root-path prefix lengths."""
    _, parents = net.adj
    retics = sorted(net.retics)
    values = set()
    for choices in product(range(2), repeat=len(retics)):
        selected = dict(zip(retics, choices, strict=True))
        paths = []
        for v in range(net.n):
            path = [v]
            while parents[v]:
                v = parents[v][selected.get(v, 0)]
                path.append(v)
            paths.append(tuple(reversed(path)))
        for a, b, c in combinations(range(net.n), 3):
            def prefix(x, y):
                matches = 0
                for left, right in zip(paths[x], paths[y]):
                    if left != right:
                        break
                    matches += 1
                return matches
            x, y, z = max(((a, b, c), (a, c, b), (b, c, a)),
                          key=lambda pair: prefix(pair[0], pair[1]))
            values.add((x, y, z))
    return values


def candidate_rules(net, a, b, seed):
    def has(x, y, z):
        return (min(x, y), max(x, y), z) in net.triples
    rest = set(range(net.n)) - {a, b}
    W = {seed} | {x for x in rest - {seed} if not has(b, seed, x)}
    outside = rest - W
    checks = (
        all(has(b, c, x) and not has(a, c, b) for c in W for x in outside | {a}),
        all(not has(b, c, d) for c, d in permutations(W, 2)),
        all(has(c, x, a) == has(b, x, a) for c in W for x in outside),
        all(not has(b, x, y) or has(a, x, y) or has(c, x, y)
            for x, y in permutations(outside, 2) for c in W),
        all(not all(has(a, c, x) for x in outside)
            or all(not has(a, x, c) and not has(a, x, b) for x in outside) for c in W),
    )
    return W, checks


def ordinary_and_retic_cherries(net):
    kids, parents = net.adj
    ordinary = set()
    retic = set()
    for a, b in permutations(range(net.n), 2):
        pa, = parents[a]
        pb, = parents[b]
        if pa == pb:
            ordinary.add((min(a, b), max(a, b)))
        elif pb in net.retics and pa in parents[pb]:
            retic.add((a, b))
    return ordinary, retic


def check_witnesses():
    for net in (FIVE, SEVEN):
        assert net.valid()
        assert net.triples == triples_by_ancestor_paths(net)
    assert FIVE.near_stacks == 1
    assert SEVEN.near_stacks == 2
    assert {x for x in (0, 3, 4) if (1, 2, x) in FIVE.triples} == {0, 3, 4}
    assert candidate_rules(FIVE, 1, 2, 4) == ({4}, (True,) * 5)
    assert ordinary_and_retic_cherries(FIVE) == (set(), {(2, 4), (3, 4)})
    assert ordinary_and_retic_cherries(SEVEN) == (set(), {(4, 6), (5, 6)})
    for anchor, other_anchor in ((4, 5), (5, 4)):
        for seed in (0, 1, 2, 3, other_anchor):
            W, checks = candidate_rules(SEVEN, anchor, 6, seed)
            if seed == other_anchor:
                assert W == {other_anchor} and checks == (True,) * 4 + (False,)
            else:
                assert not checks[0]
    print("Verified both normal witnesses by two independent triple computations.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8)
    args = parser.parse_args()
    check_witnesses()
    for n, count, _, stack_count in search(args.through):
        if n in EXPECTED:
            assert (count, stack_count) == EXPECTED[n]
    print(f"No collision among any labellings through {args.through} leaves.")


if __name__ == "__main__":
    main()
