"""Exhaustive checks on four labels, using graph restrictions and binary enumeration."""
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from canonical import Leaf, Fork, Gall, canonical, digraph

N = 4
X = tuple(range(N))
PAIRS = tuple(combinations(X, 2))
PERMS = tuple(permutations(X))


def rename(node, permutation):
    if isinstance(node, Leaf):
        return Leaf(permutation[node.name])
    if isinstance(node, Gall):
        return Gall(rename(node.high, permutation), rename(node.low, permutation))
    return Fork(frozenset(rename(child, permutation) for child in node.children))


@cache
def binary(labels):
    if len(labels) == 1:
        return (Leaf(min(labels)),)
    result = []
    for size in range(1, len(labels)):
        for subset in combinations(sorted(labels), size):
            a, b = frozenset(subset), labels - frozenset(subset)
            if min(labels) not in a:
                continue
            for left, right in product(binary(a), binary(b)):
                result += [Fork(frozenset((left, right))), Gall(left, right), Gall(right, left)]
    return tuple(result)


def paths(graph, root, target):
    if root == target:
        yield [root]
    for child in graph[root]:
        for path in paths(graph, child, target):
            yield [root, *path]


@cache
def graph_profile(node):
    root, graph, leaves = digraph(node)
    signature = []
    for a, b in PAIRS:
        x, y = leaves[a], leaves[b]
        routes = [*paths(graph, root, x), *paths(graph, root, y)]
        # IDs were allocated from descendants to ancestors.
        top = min(set.intersection(*(set(p) for p in routes)))
        keep = set().union(*(p[p.index(top):] for p in routes))
        adj = {v: graph[v] & keep for v in keep}
        while True:
            for v in adj:
                parents = [w for w in adj if v in adj[w]]
                if len(parents) == len(adj[v]) == 1:
                    adj[parents[0]].remove(v)
                    adj[parents[0]].update(adj.pop(v))
                    break
            else:
                break
        if len(adj) == 3:
            assert adj == {top: {x, y}, x: set(), y: set()}
            signature.append(1)
        else:
            assert len(adj) == 5
            side, = (v for v in adj[top] if len(adj[v]) == 2)
            hybrid, = adj[top] - {side}
            bottom, = adj[hybrid]
            other, = {x, y} - {bottom}
            assert adj[side] == {other, hybrid} and adj[x] == adj[y] == set()
            signature.append(2 if bottom == y else 3)
    return tuple(signature)


def observations(vector):
    for (x, y), value in zip(PAIRS, vector):
        if value:
            yield ('T' if value == 1 else 'R', x if value < 3 else y, y if value < 3 else x)


def permute(vector, perm):
    values = {}
    for (x, y), value in zip(PAIRS, vector):
        a, b = perm[x], perm[y]
        if a > b:
            a, b = b, a
            value = {2: 3, 3: 2}.get(value, value)
        values[a, b] = value
    return tuple(values[p] for p in PAIRS)


def main():
    displays = binary(frozenset(X))
    witnesses = {}
    for graph in displays:
        signature = graph_profile(graph)
        aut = frozenset(p for p in PERMS if rename(graph, p) == graph)
        for selected in product((False, True), repeat=len(PAIRS)):
            partial = tuple(v if b else 0 for v, b in zip(signature, selected))
            witnesses.setdefault(partial, set()).add(aut)

    choices = {v: canonical(X, observations(v)) for v in product(range(4), repeat=len(PAIRS))}
    equivariance = 0
    for v, result in choices.items():
        assert (result is not None) == (v in witnesses)
        if result is None:
            continue
        assert all(not a or a == b for a, b in zip(v, graph_profile(result)))
        group = {p for p in PERMS if permute(v, p) == v}
        target = len(group)
        while target % 2 == 0:
            target //= 2
        best = min(len(group) // len(group & aut) for aut in witnesses[v])
        assert target == best
        for p in PERMS:
            assert rename(result, p) == choices[permute(v, p)]
            equivariance += 1
    print(f"{len(displays)} binary fork/triangle networks; {len(choices)} partial collections")
    print(f"{len(witnesses)} compatible collections; all minimum symmetry orbit sizes agree")
    print(f"{equivariance} relabellings preserve the constructed network")

    chain_size = sys.getrecursionlimit() + 20
    chain = [("R", i, i + 1) for i in range(chain_size - 1)]
    result = canonical(range(chain_size + 1), chain)
    root, graph, leaves = digraph(result)
    assert len(leaves) == chain_size + 1
    assert len(graph[root]) == 2 and leaves[chain_size] in graph[root]
    print("A directed chain deeper than the Python recursion limit expands to a graph.")


if __name__ == '__main__':
    main()
