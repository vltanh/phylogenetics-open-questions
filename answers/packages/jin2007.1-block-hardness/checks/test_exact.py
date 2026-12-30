"""Cross-check clock bands, switching witnesses, cut masks and the reduction."""

from itertools import combinations, product

from direct import (best, choose, column_cost, enumerate_routes, exhaustive, expand,
                    replay, valid)
from exact import exact
from one_transfer import candidate_scores, indexed_tree
from reduction import certificate, encode, force, species, taxa, test as cut_test


def verify_legal_pairs(tree, columns, blocks):
    arcs, root, _ = indexed_tree(tree)
    for clocks in ("both", "vertical", "coparent", "stacked", "paths"):
        prices = dict(candidate_scores(tree, columns, blocks, clocks != "vertical"))
        assert prices.pop(None) == sum(column_cost(root, arcs, c) for c in columns)
        for route in enumerate_routes(arcs, 1):
            vertical, transfers = expand(arcs, route, 1)
            if valid(vertical, transfers, clocks):
                donor, recipient = [arc for arc, _ in sorted(route, key=lambda p: p[1])]
                assert prices.pop((donor, recipient)) == best(
                    root, vertical, transfers, columns, blocks)
        assert not prices


def verify_exact():
    small = ((0, 1), (2, 3))
    chain = (0, (1, (2, 3)))
    case = ((0, 1, 0, 1), (0, 1, 1, 0))
    for t in (0, (0, 1), (0, (1, 2)), small, chain):
        arcs, _, _ = indexed_tree(t)
        n = (len(arcs)+2)//2
        patterns = tuple(product((0, 1), repeat=n))
        verify_legal_pairs(t, patterns, [range(0, len(patterns), 2), range(1, len(patterns), 2)])
        for c in patterns:
            for clocks in ("both", "vertical", "coparent", "stacked"):
                blocks = [[0]]
                result = exact(t, [c], blocks, 1, clocks)
                assert result[0] == exhaustive(t, [c], blocks, 1, clocks)
                replay(t, [c], blocks, 1, clocks, result)
    for clocks in ("both", "vertical", "coparent", "stacked"):
        for t in (small, chain):
            for blocks in ([[0, 1]], [[0], [1]]):
                result = exact(t, case, blocks, 2, clocks)
                assert result[0] == exhaustive(t, case, blocks, 2, clocks)
                replay(t, case, blocks, 2, clocks, result)
                if t == small and len(blocks) == 2:
                    assert result[0] == (3 if clocks == "both" else 2)
        blocks = [[0, 2], [1]]
        columns = (case[0], (1, 1, 1, 1), case[1])
        result = exact(small, columns, blocks, 1, clocks)
        assert result[0] == exhaustive(small, columns, blocks, 1, clocks)
        replay(small, columns, blocks, 1, clocks, result)
    assert exhaustive(small, case, [[0], [1]], 2, "paths") == 2
    assert exhaustive(small, case, [[0, 1]], 2, "paths") == 3
    print("Clock-order tables and returned switchings agree with direct enumeration.")


def verify_masks(n):
    tree = species(n)
    arcs, root, _ = indexed_tree(tree)
    incoming = {v: (u, v) for u, v in arcs}
    forcing = [force(n, i) for i in range(n)]
    possible = set()
    for size in range(n+1):
        for mask in combinations(arcs, size):
            if any(column_cost(root, arcs, c, mask) > 1 for c in forcing):
                continue
            bits = tuple(int(incoming[taxa(i, 1)[0]] in mask) for i in range(n))
            assert set(mask) == {incoming[taxa(i, b)[0]] for i, b in enumerate(bits)}
            possible.add(bits)
            for u, v, p in product(range(n), range(n), (0, 1)):
                c = cut_test(n, (u, v), p)
                bonus = bits[u] == p and bits[v] != p
                assert column_cost(root, arcs, c, mask) == 2*n + 1 - bonus
    assert possible == set(product((0, 1), repeat=n))


def verify_cut(n, edges):
    cuts = tuple(product((0, 1), repeat=n))
    values = {bits: sum(bits[u] != bits[v] for u, v in edges) for bits in cuts}
    mx = max(values.values())
    for distinct in (False, True):
        tree, cols, budget, bound = encode(n, edges, mx, distinct)
        assert budget == n
        if distinct:
            assert len(set(zip(*cols))) == 6*n+1
        arcs, root, _ = indexed_tree(tree)
        for bits, value in values.items():
            vertical, transfers = expand(arcs, certificate(bits), n)
            assert valid(vertical, transfers, "both")
            assert valid(vertical, transfers, "paths")
            displays = [choose(vertical, transfers, a) for a in range(1 << n)]
            assert all(len({u for u, _ in show}) == len(show) - 6*n for show in displays)
            prices = {}
            for column in set(cols):
                score = [column_cost(root, show, column) for show in displays]
                assert score[-1] == min(score)
                prices[column] = score[-1]
            assert sum(prices[c] for c in cols) + value == bound + mx


def verify_reduction():
    for n in (1, 2, 3):
        verify_masks(n)
    for n in (1, 2, 3, 4):
        edges = list(combinations(range(n), 2))
        verify_cut(n, edges)
        verify_cut(n, edges + [(0, 0), (0, n-1), (0, n-1)])
    print("Receivers, branch masks, all-switch witnesses and singleton costs checked.")


if __name__ == "__main__":
    verify_reduction()
    verify_exact()
