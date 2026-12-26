"""Independent directed path unions and terminal survival on decorated generators."""

from collections import defaultdict
from graphlib import TopologicalSorter
from itertools import combinations, product

from generators import decorate, shapes
from reconstruct import edge, neighbors, simplify


def rooting(net):
    arcs = {(a, b) for a, b, d in net.edges if d}
    parents = {b for a, b in arcs}
    forest = {e for e in net.edges if not e[2]}
    adj = neighbors(forest)
    reached = set(parents)
    stack = list(parents)
    root = -1
    projection = {(a, b): edge(a, b, True) for a, b in arcs}
    while True:
        while stack:
            v = stack.pop()
            for w, e in adj[v]:
                if w not in reached:
                    reached.add(w)
                    stack.append(w)
                    projection[v, w] = e
        if set(adj) <= reached:
            break
        assert root not in reached
        a, b, d = e = min(e for e in forest if e[0] not in reached)
        reached.update((root, a, b))
        stack.extend((a, b))
        projection[root, a] = projection[root, b] = e
    assert set(projection.values()) == net.edges
    previous = defaultdict(list)
    for u, v in projection:
        previous[v].append(u)
    paths = {root: [(root,)]}
    for v in TopologicalSorter(previous).static_order():
        if v != root:
            paths[v] = [p+(v,) for u in previous[v] for p in paths[u]]
    return paths, projection


def legs(first, second):
    common = set(first) & set(second)
    apex = next(v for v in reversed(first) if v in common)
    return first[first.index(apex):], second[second.index(apex):]


def check(net, tips):
    paths, projection = rooting(net)
    def image(p, q):
        return {projection[u, v] for leg in (p, q) for u, v in zip(leg, leg[1:])}

    by_pair = {}
    for a, b in combinations(sorted(net.leaves), 2):
        groups = product(paths[net.leaves[a]], paths[net.leaves[b]])
        by_pair[a, b] = set().union(*(image(*legs(p, q)) for p, q in groups))
    cycles = []
    for sink in tips:
        terminal = "t"+str(sink)
        for p, q in combinations(paths[sink], 2):
            left, right = legs(p[:-1], q[:-1])
            left, right = left+(sink,), right+(sink,)
            if len(left) == len(right) == 2:
                continue
            if left[-2] == right[-2]:
                continue
            arcs = image(left, right)
            vertices = {v for u, w, _ in arcs for v in (u, w)}
            cycles.append((terminal, vertices))
            for other in net.leaves.keys() - {terminal}:
                assert arcs <= by_pair[tuple(sorted((terminal, other)))]
    assert {y for y, _ in cycles} == {"t"+str(t) for t in tips}
    graph = neighbors(net.edges)
    for selected in combinations(sorted(net.leaves), 3):
        used = set().union(*(by_pair[p] for p in combinations(selected, 2)))
        answer = net.restricted(selected)
        assert simplify(used, set(answer.leaves.values())) == answer.edges
        reduced = neighbors(answer.edges)
        for y, vertices in cycles:
            if y not in selected:
                continue
            on_cycle = any(graph[net.leaves[x]][0][0] in vertices for x in selected if x != y)
            adjacent = any(z != y and z in selected and vertices & other
                           for z, other in cycles)
            if on_cycle or adjacent:
                v = reduced[answer.leaves[y]][0][0]
                assert sum(e[2] and e[1] == v for _, e in reduced[v]) == 2


if __name__ == "__main__":
    for level in (2, 3):
        for tips, links in shapes(level):
            for count in (1, 2):
                check(decorate(tips, links, [count]*len(links)), tips)
    print("PASS: directed cycle arms, mixed restrictions and terminal survival")
