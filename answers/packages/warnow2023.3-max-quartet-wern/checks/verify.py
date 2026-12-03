"""Small exact checks of the WERN switching, reduction and approximation."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb


def edge(a, b):
    return tuple(sorted((a, b)))


def connected(edges, start):
    seen = {start}
    pending = [start]
    while pending:
        v = pending.pop()
        for a, b in edges:
            if v == a and b not in seen:
                pending.append(b)
                seen.add(b)
            if v == b and a not in seen:
                pending.append(a)
                seen.add(a)
    return seen


def resolutions(y):
    a, b, c, d = y
    return tuple((edge(x, z), edge(v, t)) for (x, z), (v, t) in
                 (((a, b), (c, d)), ((a, c), (b, d)), ((a, d), (b, c))))


def quartet(edges, y):
    for e in edges:
        side = set(y) & connected(edges - {e}, e[0])
        if len(side) == 2:
            return tuple(sorted((tuple(sorted(side)), tuple(sorted(set(y) - side)))))
    raise ValueError("missing quartet")


def chain_cycle(vertices):
    base = {edge(a, b) for a, b in zip(vertices, vertices[1:])}
    borrow = edge(vertices[0], vertices[-1])
    choices = (borrow, edge(vertices[0], vertices[1]), edge(vertices[-2], vertices[-1]))
    return base | {borrow}, choices


def inspect_switches(graph, cycles, mode):
    return graph - {cuts[i] for cuts, i in zip(cycles, mode)}


def cyclic_split(order, q):
    linear = {v: i for i, v in enumerate(order)}
    positions = sorted((linear[v], i) for i, pair in enumerate(q) for v in pair)
    return [x[1] for x in positions] not in ([0, 1, 0, 1], [1, 0, 1, 0])


def small_single_cycle(n, a):
    s = n-2*a
    cycle, choices = chain_cycle(list(range(s+2)))
    graph = cycle | {edge(i, s+1+i) for i in range(1, s+1)}
    leaves = list(range(s+2, 2*s+2))
    next_vertex = 2*s+2
    for bottom in (0, s+1):
        parent = bottom
        for i in range(a-1):
            branch, tip = next_vertex, next_vertex+1
            graph |= {edge(parent, branch), edge(branch, tip)}
            leaves.append(tip)
            parent = branch
            next_vertex += 2
        graph.add(edge(parent, next_vertex))
        leaves.append(next_vertex)
        next_vertex += 1
    trees = [inspect_switches(graph, (choices,), (i,)) for i in range(3)]
    return leaves, trees


def test_template():
    for n in range(6, 15):
        a = n//6
        s = n-2*a
        leaves, trees = small_single_cycle(n, a)
        doubles = sum(len({quartet(tree, y) for tree in trees}) == 2
                      for y in combinations(leaves, 4))
        assert doubles == 2*a*comb(s, 3) + a*a*comb(s, 2)
    for n in range(6, 501):
        a = n//6
        s = n-2*a
        assert 81*(2*a*comb(s, 3)+a*a*comb(s, 2)) >= 44*comb(n, 4)


def test_two_cycles():
    ring_a, cuts_a = chain_cycle(list(range(6)))
    ring_b, cuts_b = chain_cycle(list(range(6, 12)))
    graph = ring_a | ring_b | {edge(2, 8)}
    attachments = sorted(set(range(12)) - {2, 8})
    leaves = list(range(12, 22))
    graph |= set(zip(attachments, leaves))
    switches = {(a, b): inspect_switches(graph, (cuts_a, cuts_b), (a, b))
                for a, b in product(range(3), repeat=2)}
    cases = 0
    for y in combinations(leaves, 4):
        actual = {mode: quartet(t, y) for mode, t in switches.items()}
        full = set(actual.values())
        assert len(full) <= 2
        assert full == {actual[i, i] for i in range(3)}
        genetic = actual[0, 0]
        gain_a = {actual[i, 0] for i in range(3)} - {genetic}
        gain_b = {actual[0, i] for i in range(3)} - {genetic}
        assert not gain_a & gain_b
        assert full == {genetic} | gain_a | gain_b
        cases += 1
    return cases


def test_anchored():
    ring, cuts = chain_cycle(list(range(6)))
    graph = ring | {edge(i, i+6) for i in range(6)}
    trees = [inspect_switches(graph, (cuts,), (j,)) for j in range(3)]
    cycles = 0
    for order in permutations(range(1, 6)):
        position_order = (0, *order)
        positions = {taxon: i+6 for i, taxon in enumerate(position_order)}
        for t in combinations(range(1, 6), 3):
            y = tuple(positions[i] for i in (0, *t))
            full = {quartet(tree, y) for tree in trees}
            for x, z, v in permutations(t):
                first = ((0, z), tuple(sorted((x, v))))
                second = ((0, v), tuple(sorted((x, z))))
                actual = 0
                for q in (first, second):
                    indexed = tuple(sorted(tuple(sorted(positions[a] for a in pair)) for pair in q))
                    actual += indexed in full
                    assert (indexed in full) == cyclic_split(position_order, q)
                rank = {a: i for i, a in enumerate(order)}
                expected = 1 + (min(rank[z], rank[v]) < rank[x] < max(rank[z], rank[v]))
                assert actual == expected
                cycles += 1
    return cycles


def test_expectation():
    n = 6
    leaves, trees = small_single_cycle(n, 1)
    support = [
        tuple((tuple(sorted((i, j))), tuple(sorted((k, l)))) for (i, j), (k, l) in resolutions(y))
        for y in combinations(range(n), 4)
    ]
    weights = {tuple(sorted(q)): Fraction(1 + i % 7, 1 + i % 3)
               for i, q in enumerate(q for group in support for q in group)}
    display = {quartet(tree, y) for tree in trees for y in combinations(leaves, 4)}
    def score(order):
        return sum(w for q, w in weights.items() if tuple(sorted(
            tuple(sorted(order[i] for i in pair)) for pair in q)) in display)

    scores = [(order, score(order)) for order in permutations(leaves)]
    mean = sum(s for _, s in scores)/len(scores)
    m = 2*comb(4, 3)+comb(4, 2)
    assert mean == Fraction(comb(6, 4)+m, 3*comb(6, 4))*sum(weights.values())
    for i in range(n):
        by_leaf = {}
        for row in scores:
            by_leaf.setdefault(row[0][i], []).append(row)
        scores = max(by_leaf.values(), key=lambda rows: sum(v for _, v in rows)/len(rows))
    assert len(scores) == 1 and scores[0][1] >= mean


def test_path_packing():
    children = ((1, 2), (3, 4), (5, 6), (), (), (), ())
    paths = (
        {0, 1, 2}, {0, 1, 3, 2, 5}, {1, 3, 4},
        {2, 5, 6}, {0, 1, 4, 2}, {3}, {6},
    )
    for seed in range(37):
        gain = [((i+3)*seed+7*i) % 19 for i in range(len(paths))]

        @cache
        def value(v, incoming):
            def pass_to_children(p):
                return sum(value(u, p if p is not None and u in paths[p] else None)
                           for u in children[v])

            if incoming is not None:
                return pass_to_children(incoming)
            opts = [gain[p]+pass_to_children(p) for p, verts in enumerate(paths)
                    if min(verts) == v]
            return max([pass_to_children(None), *opts])

        global_opt = 0
        for choose in product((False, True), repeat=len(paths)):
            picked = [p for p, bit in enumerate(choose) if bit]
            sets = [paths[p] for p in picked]
            if sum(map(len, sets)) == len(set().union(*sets)):
                global_opt = max(global_opt, sum(gain[p] for p in picked))
        assert value(0, None) == global_opt
    return 37


def main():
    test_template()
    cases = test_two_cycles()
    reductions = test_anchored()
    test_expectation()
    packings = test_path_packing()
    print(f"Verified {cases} two-cycle supports, {reductions} anchored constraint/order cases, "
          f"{packings} path-packing instances, the one-cycle guarantee and exact conditional expectations.")


if __name__ == "__main__":
    main()
