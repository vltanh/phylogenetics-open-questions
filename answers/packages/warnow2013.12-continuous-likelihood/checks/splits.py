"""Exhaustive checks of split recovery and strict consensus, including multifurcations."""

from collections import defaultdict
from itertools import combinations, product


def insert(tree, label):
    for a, b in tree:
        yield [edge for edge in tree if edge != (a, b)] + [
            (a, -label), (b, -label), (label, -label)
        ]


def contract(tree):
    inner = [e for e in tree if max(e) < 0]
    for bits in product([False, True], repeat=len(inner)):
        groups = {v: v for e in tree for v in e}
        for (u, v), merge in zip(inner, bits, strict=True):
            if merge:
                x, y = groups[u], groups[v]
                groups = {t: x if z == y else z for t, z in groups.items()}
        yield [(groups[u], groups[v]) for u, v in tree if groups[u] != groups[v]]


def adjacency(tree):
    out = defaultdict(set)
    for i, j in tree:
        out[i].add(j)
        out[j].add(i)
    return out


def side(graph, i, parent):
    if i > 0:
        return frozenset({i})
    return frozenset().union(*(side(graph, x, i) for x in graph[i] if x != parent))


def systems(binary):
    representatives = {}
    for tree in binary:
        for candidate in contract(tree):
            graph = adjacency(candidate)
            partitions = frozenset(frozenset({side(graph, i, j), side(graph, j, i)})
                                   for i, j in candidate if max(i, j) < 0)
            representatives[partitions] = candidate
    return representatives


def links(graph, i, parent, bound):
    result = []

    def visit(v, prev):
        if v > 0:
            return 0, v
        descendants = sorted(visit(x, v) for x in graph[v] if x != prev)
        assert len(descendants) >= 2
        t, label = descendants[0]
        for depth, other in descendants[1:]:
            assert t + 1 <= depth + 1 <= bound
            result.append(frozenset({label, other}))
        return t + 1, label

    visit(i, parent)
    cluster = set(side(graph, i, parent))
    assert len(result) == len(cluster) - 1
    component = set(result[0])
    for _ in result:
        for edge in result:
            if component.intersection(edge):
                component.update(edge)
    assert component == cluster
    return result


def check(trees, n):
    split = defaultdict(int)
    display = defaultdict(int)
    refinements = defaultdict(int)
    for index, partitions in enumerate(trees):
        bit = 1 << index
        for cut in partitions:
            split[cut] |= bit
            left, right = cut
            for ab in combinations(left, 2):
                for cd in combinations(right, 2):
                    display[frozenset({frozenset(ab), frozenset(cd)})] |= bit
        if len(partitions) == n - 3:
            for k in range(n - 2):
                for subset in combinations(partitions, k):
                    refinements[frozenset(subset)] |= bit
    for partitions, edges in trees.items():
        graph = adjacency(edges)
        for i, j in edges:
            if max(i, j) > 0:
                continue
            cut = frozenset({side(graph, i, j), side(graph, j, i)})
            compatible = (1 << len(trees)) - 1
            h = 1 + (n - 1).bit_length()
            for ab, cd in product(links(graph, i, j, h), links(graph, j, i, h)):
                compatible &= display[frozenset({ab, cd})]
            assert compatible == split[cut]
        # Every resolution of a true multifurcation has the same score in the
        # zero-length limit on the inserted branches, at the true parameters.
        keep = refinements[partitions]
        assert keep
        assert {s for s, mask in split.items() if keep & mask == keep} == partitions


if __name__ == "__main__":
    binary = [[(1, -3), (2, -3), (3, -3)]]
    for n in range(4, 8):
        binary = [tree for old in binary for tree in insert(old, n)]
        trees = systems(binary)
        check(trees, n)
        print(f"{n} labels, verified split tests and consensus on {len(trees)} topologies")
