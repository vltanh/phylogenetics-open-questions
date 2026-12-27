"""Exhaustive checks with a separate recursive cherry-reduction simulator."""

from functools import cache
from itertools import combinations, product
from math import comb
from random import Random
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from color_cover import (BinaryTree, conflicts, graph_instance, minimum_coloring, portfolio,
                         survival_instance, triple_instance, two_colors)
from pairs import mixed_pairs, ordinary_pairs
from network import Network, diamond, minimum, reductions, represent, verify


def restrict(tree, retained):
    if not isinstance(tree, tuple):
        return tree if tree in retained else None
    left, right = (restrict(child, retained) for child in tree)
    if left is None:
        return right
    if right is None:
        return left
    return left, right


def pick(tree, x, y):
    if not isinstance(tree, tuple):
        return tree
    if tree in ((x, y), (y, x)):
        return y
    return tuple(pick(child, x, y) for child in tree)


def apply(tree, moves):
    for x, y in moves:
        tree = pick(tree, x, y)
    return tree


def legal_pairs(tree):
    if isinstance(tree, tuple):
        left, right = tree
        if not isinstance(left, tuple) and not isinstance(right, tuple):
            yield left, right
            yield right, left
        else:
            for child in tree:
                yield from legal_pairs(child)


@cache
def legal_sequences(tree):
    if not isinstance(tree, tuple):
        return ((),)
    return tuple((pair,) + suffix for pair in legal_pairs(tree)
                 for suffix in legal_sequences(pick(tree, *pair)))


@cache
def all_trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    trees = []
    for size in range(len(labels) - 1):
        for subset in combinations(labels[1:], size):
            left = (labels[0],) + subset
            right = tuple(v for v in labels if v not in left)
            for a in all_trees(left):
                for b in all_trees(right):
                    trees.append((a, b))
    return tuple(trees)


def bits_from_sequence(index, moves):
    deleted_at = {x: i for i, (x, _) in enumerate(moves)}
    latest, bits = [], {}
    for v, node in enumerate(index.nodes):
        if isinstance(node, tuple):
            a, b = node
            bits[v] = latest[b] > latest[a]
            latest.append(max(latest[a], latest[b]))
        else:
            latest.append(deleted_at.get(node, len(moves)))
    return bits


def check_profiles():
    trees, decisions = 0, 0
    for n in range(1, 6):
        for tree in all_trees(tuple(range(n))):
            trees += 1
            index = BinaryTree(tree)
            requests = []
            for size in range(1, n + 1):
                for subset in combinations(range(n), size):
                    requests.append((restrict(tree, subset),
                                     index.requirements(subset),
                                     index.requirements(subset, survival=True)))
            for moves in legal_sequences(tree):
                full = apply(tree, moves)
                orientation = bits_from_sequence(index, moves)
                canonical, final = index.sequence(orientation)
                assert apply(tree, canonical) == final == full
                for target, ordinary, survival in requests:
                    result = apply(target, moves)
                    assert (not isinstance(result, tuple)) == all(
                        orientation[v] == state for v, state in ordinary.items())
                    assert (result == full) == all(
                        orientation[v] == state for v, state in survival.items())
                    decisions += 2
    return trees, decisions


def color_graph(n, edges, budget):
    neighbors = [set() for _ in range(n)]
    for a, b in edges:
        neighbors[a].add(b)
        neighbors[b].add(a)
    order = sorted(range(n), key=lambda v: -len(neighbors[v]))
    coloring = [-1] * n

    def search(i):
        if i == n:
            return list(coloring)
        v = order[i]
        banned = {coloring[w] for w in neighbors[v]}
        for color in range(budget):
            if color not in banned:
                coloring[v] = color
                result = search(i + 1)
                if result is not None:
                    return result
        coloring[v] = -1
        return None

    return search(0)


def check_graphs():
    count, reconstructions = 0, 0
    for n in range(6):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = {edge for i, edge in enumerate(possible) if mask & (1 << i)}
            count += 1
            for k in range(n + 1):
                proper = color_graph(n, edges, k)
                if proper is not None:
                    break
            for perfect in (False, True):
                tree, targets = graph_instance(range(n), edges, perfect=perfect)
                index = BinaryTree(tree)
                profiles = [index.requirements(target) for target in targets]
                assert conflicts(profiles) == edges
                colored = two_colors(profiles)
                assert (colored is not None) == (k <= 2)
                if colored is not None:
                    assert all(colored[a] != colored[b] for a, b in edges)
                rows = portfolio(index, profiles, proper)
                assert len(rows) == k
                for target in targets:
                    restricted = restrict(tree, target)
                    assert any(not isinstance(apply(restricted, moves), tuple) for moves in rows)
                reconstructions += 1
    return count, reconstructions


def check_rows(tree, requests, rows, k):
    assert rows is not None and len(rows) <= k
    for moves in rows:
        now = tree
        for pair in moves:
            following = pick(now, *pair)
            assert following != now
            now = following
        assert not isinstance(now, tuple)
    for target, survival in requests:
        q = restrict(tree, target)
        def success(row):
            out = apply(q, row)
            return not isinstance(out, tuple) and (not survival or out == apply(tree, row))
        assert any(map(success, rows))


def direct_bound(tree, atoms):
    # Direct replay determines the bitmask covered by each effective row.
    traces = [restrict(tree, a) for a, _ in atoms]
    choices = set()
    for moves in legal_sequences(tree):
        last = apply(tree, moves)
        bits = 0
        for j, (trace, (_, mode)) in enumerate(zip(traces, atoms, strict=True)):
            verdict = apply(trace, moves)
            if not isinstance(verdict, tuple) and (not mode or verdict == last):
                bits |= 1 << j
        choices.add(bits)

    @cache
    def best(mask):
        if not mask:
            return 0
        return 1 + min(best(mask & ~q) for q in choices if q & (mask & -mask))
    return best


def check_pairs():
    rng = Random(775)
    for n in range(1, 6):
        labels = tuple(range(n))
        pairs = tuple(combinations(labels, 2))
        atoms = [(pair, mode) for pair in pairs for mode in [False, True]]
        atoms += [((x,), True) for x in labels]
        for tree in all_trees(labels):
            best = direct_bound(tree, atoms)
            index = BinaryTree(tree)
            for chosen in range(1 << len(pairs)):
                mask = sum(1 << (2*j) for j in range(len(pairs)) if chosen & (1 << j))
                req = [atom for j, atom in enumerate(atoms) if mask & (1 << j)]
                k = best(mask)
                targets = [a for a, _ in req]
                rows = ordinary_pairs(index, targets, k)
                assert len(rows) == k
                if n < 5 or rng.randrange(40) == 0:
                    check_rows(tree, req, rows, k)
                if k:
                    assert ordinary_pairs(index, targets, k-1) is None
            modes = (product(range(3), repeat=len(pairs)) if n <= 4 else
                     (rng.choices([0, 1, 2], k=len(pairs)) for _ in range(12)))
            for assignment in modes:
                mask = sum(1 << (2*j + state - 1) for j, state in enumerate(assignment) if state)
                req = [atom for j, atom in enumerate(atoms) if mask & (1 << j)]
                k = best(mask)
                if n == 5 and k > 3:
                    assert mixed_pairs(index, req, 3) is None
                    continue
                rows = mixed_pairs(index, req, k)
                assert len(rows) == k
                check_rows(tree, req, rows, k)
                if k:
                    assert mixed_pairs(index, req, k-1) is None
            singleton_mask = sum(1 << (2*len(pairs) + j) for j in range(n))
            assert best(singleton_mask) == n
            if n <= 3:
                req = [((x,), True) for x in range(n)]
                check_rows(tree, req, mixed_pairs(index, req, n), n)
                assert mixed_pairs(index, req, n-1) is None
            req = [((0,), False)]
            check_rows(tree, req, ordinary_pairs(index, [(0,)], 1), 1)
            assert ordinary_pairs(index, [(0,)], 0) is None
    # Combining a repeated pair with a survival requirement.
    tree = (0, (1, 2))
    index = BinaryTree(tree)
    req = [((0, 1), False), ((0, 1), True), ((2,), True)]
    assert mixed_pairs(index, req, 1) is None
    check_rows(tree, req, mixed_pairs(index, req, 2), 2)


def vertex_cover(n, edges):
    for k in range(n+1):
        for labels in combinations(range(n), k):
            if all(set(edge).intersection(labels) for edge in edges):
                return k
    raise AssertionError("missing full vertex set")


def check_reductions():
    for n in range(6):
        possible = tuple(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = {edge for i, edge in enumerate(possible) if mask & (1 << i)}
            graph_color = next(k for k in range(n+1) if color_graph(n, edges, k) is not None)
            tree, targets = triple_instance(n, edges)
            index = BinaryTree(tree)
            assert len(index.labels) == 2*n+1
            assert all(0 in a and len(a) == 3 for a in targets.values())
            requests = [(a, u < v) for (u, v), a in targets.items()]
            profiles = [index.requirements(a, survival=m) for a, m in requests]
            expected = {(i, j) for (i, (u, v)), (j, (x, y)) in
                        combinations(enumerate(targets), 2) if v == x or y == u}
            assert conflicts(profiles) == expected
            bound = next(k for k in range(n+1) if graph_color <= comb(k, k//2))
            rows = portfolio(index, profiles, minimum_coloring(profiles))
            assert len(rows) == bound
            check_rows(tree, requests, rows, bound)
            if n <= 4:
                tree, targets = survival_instance(n, edges)
                index = BinaryTree(tree)
                requests = [(a, True) for a in targets]
                profiles = [index.requirements(a, survival=True) for a in targets]
                rows = portfolio(index, profiles, minimum_coloring(profiles))
                k = vertex_cover(n, edges) + len(edges)
                assert len(rows) == k
                check_rows(tree, requests, rows, k)
    tree, _ = triple_instance(2200, [])
    index = BinaryTree(tree)
    picks, _ = index.sequence(index.requirements([0, 1, 4400]))
    assert len(picks) == 4400


def check_networks():
    star = Network("r", frozenset(("r", x) for x in "012"))
    wide = Network("r", frozenset({("r", "a"), ("r", "b"), ("r", "c"), ("a", "h"),
                                    ("b", "h"), ("c", "h"), ("h", "3"), ("a", "0"),
                                    ("b", "1"), ("c", "2")}))
    row = (("3", "0"), ("3", "1"), ("3", "2"), ("2", "0"), ("1", "0"))
    for graph in (wide, star):
        graph.check_tree_child()
        assert graph.normal()
        try:
            graph.check_binary()
        except ValueError:
            pass
        else:
            raise AssertionError("a nonbinary graph was accepted")
    requests = [(star, True), (wide, False)]
    assert verify(wide, requests, [row], 1, tree_child=True)
    assert not verify(wide, requests, [row[1:]], 1, tree_child=True)
    assert len(minimum(wide, requests, tree_child=True)) == 1
    upper = diamond()
    upper.check_tree_child()
    assert upper.normal() and len(upper.reticulations) == 1
    row = (("p", "port"), ("p", "q"), ("q", "port"))
    assert verify(upper, [(upper, True)], [row], 1, tree_child=True)
    assert not verify(upper, [(upper, True)], [row + (row[-1],)], 1)
    assert not verify(upper, [(upper, True)], [], 1)
    isolated = Network("p", frozenset())
    assert minimum(upper, [(isolated, True)], tree_child=True) is None
    any_row = minimum(upper, [(isolated, True)])
    assert verify(upper, [(isolated, True)], any_row, 1)
    assert minimum(upper, []) == ()
    assert verify(upper, [], (), 0)
    assert verify(isolated, [(isolated, True)], ((),), 1)
    for n in range(1, 5):
        for tree in all_trees(tuple(range(n))):
            index = BinaryTree(tree)
            graph = represent(index)
            syntax = {tuple((str(x), str(y)) for x, y in s): str(apply(tree, s))
                      for s in legal_sequences(tree)}
            assert dict(reductions(graph)) == dict(reductions(graph, tree_child=True)) == syntax
    for n in (2, 3):
        tree, targets = triple_instance(n, combinations(range(n), 2))
        index = BinaryTree(tree)
        full = upper.fill("port", represent(index))
        full.check_tree_child()
        assert full.normal() and full.reticulations == upper.reticulations
        for keep in (False, True):
            requests = []
            for (x, y), target in targets.items():
                net = represent(index, target)
                if keep:
                    net = upper.fill("port", net)
                assert len(net.leaves) == (5 if keep else 3)
                assert net.reticulations == (full.reticulations if keep else ())
                assert net.normal()
                requests.append((net, keep and x < y))
            for tc in (False, True):
                if n == 3 and not tc:
                    continue
                rows = minimum(full, requests, tree_child=tc)
                assert len(rows) == n and verify(full, requests, rows, n, tree_child=tc)
                assert not verify(full, requests, rows, n-1, tree_child=tc)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("verification requires Python assertions")
    check_profiles()
    check_graphs()
    print("Direct cherry simulation, profiles and graph embeddings pass.", flush=True)
    check_pairs()
    check_reductions()
    print("Loss matching, mixed tables, survival pairs and anchored triples pass.", flush=True)
    check_networks()
    print("Graph replay and normal network substitutions pass.")
