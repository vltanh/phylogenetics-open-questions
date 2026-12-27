"""Finite DAG emitting the centers whose two unit edit distances total at most B.

Input graphs use topologically numbered vertices, a start, final vertices,
and labeled arcs. None is an epsilon label. Output graphs use the same convention.
"""
from collections import defaultdict, deque


class Graph:
    def __init__(self, start, finals, edges):
        self.start = start
        self.finals = frozenset(finals)
        self.edges = defaultdict(list)
        for u, label, v in edges:
            self.edges[u].append((label, v))

    def words(self):
        def visit(u):
            if u in self.finals:
                yield ''
            for c, v in self.edges[u]:
                for suffix in visit(v):
                    yield (c or '') + suffix
        return set(visit(self.start))


def normalize(graph):
    """Read zero or more epsilon edges before each letter or final acceptance."""
    vertices = {graph.start, *graph.finals, *graph.edges}
    vertices.update(v for arcs in graph.edges.values() for _, v in arcs)
    closure = {}
    for u in sorted(vertices, reverse=True):
        reach = {u}
        for c,v in graph.edges[u]:
            if v <= u:
                raise ValueError('input DAG must be topologically numbered')
            if c is None:
                reach.update(closure[v])
        closure[u] = reach
    arcs = {(u,c,v) for u in vertices for x in closure[u]
            for c,v in graph.edges[x] if c is not None}
    return Graph(graph.start, {u for u in vertices if closure[u] & graph.finals}, arcs)


def detours(g, h, alphabet, budget, regular=False):
    if budget < 0:
        raise ValueError('budget must be nonnegative')
    g, h = normalize(g), normalize(h)
    start = (g.start, h.start, budget)
    queue, seen = deque([start]), {start}
    edges, finals = [], set()
    while queue:
        state = queue.popleft()
        u,v,t = state
        if u in g.finals and v in h.finals:
            finals.add(state)
        moves = [(None,a,v,1) for _,a in g.edges[u]]
        moves += [(None,u,b,1) for _,b in h.edges[v]]
        for a,i in [(None,u),*g.edges[u]]:
            for b,j in [(None,v),*h.edges[v]]:
                if regular and a is None and b is None:
                    continue
                moves.extend((c,i,j,int(c!=a)+int(c!=b)) for c in alphabet)
        for c,i,j,cost in set(moves):
            if cost > t:
                continue
            target = (i,j,t-cost)
            edges.append((state,c,target))
            if target not in seen:
                queue.append(target)
                seen.add(target)
    return Graph(start, finals, edges)


def string_graph(s):
    return Graph(0, [len(s)], [(i,c,i+1) for i,c in enumerate(s)])
