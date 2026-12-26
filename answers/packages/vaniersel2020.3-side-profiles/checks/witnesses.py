"""Construct literal finite witnesses and check the matrices and theta profiles."""
from collections import deque
from itertools import product


class Graph:
    def __init__(self):
        self.adj = []
        self.leaves = []

    def vertex(self):
        v = len(self.adj)
        self.adj.append(set())
        return v

    def edge(self, u, v):
        assert u != v and v not in self.adj[u]
        self.adj[u].add(v)
        self.adj[v].add(u)

    def arm(self, k, theta):
        port = self.vertex()
        chain = [self.vertex() for _ in range(k)]
        if theta:
            a, b = self.vertex(), self.vertex()
            self.edge(a, b)
            self.edge(a, port)
            self.edge(b, port)
            walk = [a, *chain, b]
        else:
            walk = [port, *chain, port]
        for u, v in zip(walk, walk[1:]):
            self.edge(u, v)
        for v in chain:
            x = self.vertex()
            self.edge(x, v)
            self.leaves.append(x)
        return port

    def bfs(self, source, blocked=None):
        dist, queue = {source: 0}, deque([source])
        while queue:
            u = queue.popleft()
            for v in self.adj[u]:
                if v in dist or (u, v) == blocked or (v, u) == blocked:
                    continue
                dist[v] = dist[u] + 1
                queue.append(v)
        return dist

    def matrix(self):
        distances = [self.bfs(x) for x in self.leaves]
        return [[dist[y] for y in self.leaves] for dist in distances]

    def blocks(self):
        assert len(self.bfs(0)) == len(self.adj)
        assert all(len(row) == (1 if u in self.leaves else 3) for u, row in enumerate(self.adj))
        reduced = [set(row) for row in self.adj]
        for u, row in enumerate(self.adj):
            for v in row:
                if u < v and v not in self.bfs(u, (u, v)):
                    reduced[u].remove(v)
                    reduced[v].remove(u)
        profiles, vertex_ranks = [], {}
        for start in range(len(reduced)):
            if start in vertex_ranks:
                continue
            todo, found = [start], {start}
            while todo:
                for v in reduced[todo.pop()] - found:
                    found.add(v)
                    todo.append(v)
            rank = sum(len(reduced[u]) for u in found) // 2 - len(found) + 1
            assert rank <= 2
            vertex_ranks.update(dict.fromkeys(found, rank))
            if rank == 2:
                a, b = sorted(v for v in found if len(reduced[v]) == 3)
                counts = []
                for v in reduced[a]:
                    last, count = a, 0
                    while v != b:
                        nxt, = reduced[v] - {last}
                        last, v = v, nxt
                        count += 1
                    counts.append(count)
                profiles.append(tuple(sorted(counts)))
        return sorted(profiles), vertex_ranks


def pair(k, l, swapped):
    graph = Graph()
    left, right = graph.arm(k, not swapped), graph.arm(l, swapped)
    graph.edge(left, right)
    return graph


def tripod(ks, swapped):
    graph = Graph()
    outer = [graph.arm(k, swapped) for k in ks]
    if swapped:
        center = graph.vertex()
        for v in outer:
            graph.edge(center, v)
    else:
        a, b = graph.vertex(), graph.vertex()
        for v in outer:
            p = graph.vertex()
            graph.edge(a, p)
            graph.edge(b, p)
            graph.edge(v, p)
    return graph


def run():
    count = 0
    for size in (2, 3):
        for ks in product((2, 3), repeat=size):
            if size == 2:
                first, second = [pair(*ks, swap) for swap in (False, True)]
            else:
                first, second = [tripod(ks, swap) for swap in (False, True)]
            assert first.matrix() == second.matrix()
            pf, ranks = first.blocks()
            pg, others = second.blocks()
            if size == 2:
                assert pf == [(0, 1, ks[0])] and pg == [(0, 1, ks[1])]
            else:
                assert pf == [(1, 1, 1)] and pg == sorted((0, 1, k) for k in ks)
            # A label-fixing isomorphism preserves the cycle rank of its
            # neighbor's nonbridge component.
            u, = first.adj[first.leaves[0]]
            v, = second.adj[second.leaves[0]]
            assert ranks[u] != others[v]
            count += 1
    m = tripod((2, 2, 2), False).matrix()
    assert all(d == (0 if i == j else 3 if i//2 == j//2 else 8)
               for i, row in enumerate(m) for j, d in enumerate(row))
    print(f"{count} finite network pairs passed: degree, level, shortest matrix, "
          "all theta profiles and a label-preserving isomorphism obstruction.")


if __name__ == "__main__":
    run()
