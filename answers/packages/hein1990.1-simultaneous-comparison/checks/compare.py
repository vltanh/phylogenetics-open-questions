"""Exact simultaneous comparison of finite, single-letter sequence DAGs."""
from dataclasses import dataclass
from itertools import product
from math import inf


@dataclass
class Graph:
    # Vertices have consecutive topological numbers, with source zero.
    edges: list
    finals: set

    def words(self, start=0):
        found = set()
        if start in self.finals:
            found.add('')
        for symbol, target in self.edges[start]:
            for suffix in self.words(target):
                found.add(symbol + suffix)
        return found


def block_costs(graph, alphabet):
    size = len(graph.edges)
    if not size or any(v <= u or v >= size or a not in alphabet
                       for u, outgoing in enumerate(graph.edges) for a, v in outgoing):
        raise ValueError('expected a topologically numbered letter DAG')
    blocks = []
    stop = []
    for start in range(size):
        dist = [inf] * size
        dist[start] = 0
        local = {c: {} for c in alphabet}
        for u in range(start, size):
            if dist[u] == inf:
                continue
            for c in alphabet:
                local[c][u] = min(local[c].get(u, inf), dist[u] + 1)
            for a, v in graph.edges[u]:
                dist[v] = min(dist[v], dist[u] + 1)
                for c in alphabet:
                    local[c][v] = min(local[c].get(v, inf), dist[u] + (a != c))
        blocks.append(local)
        stop.append(min((dist[f] for f in graph.finals), default=inf))
    return blocks, stop


def compare(graphs, alphabet):
    """Return minimum total distance and a letter DAG for all optimal centers."""
    if not graphs:
        raise ValueError('at least one input graph is required')
    alphabet = tuple(dict.fromkeys(alphabet))
    tables = [block_costs(g, alphabet) for g in graphs]
    dims = [range(len(g.edges)) for g in graphs]
    states = list(product(*dims))
    ids = {q: i for i, q in enumerate(states)}
    value = {}
    edges = [[] for _ in states]
    finals = set()
    for state in reversed(states):
        stop = sum(tables[i][1][u] for i, u in enumerate(state))
        best = stop
        choices = []
        for c in alphabet:
            options = [tables[i][0][u][c].items() for i, u in enumerate(state)]
            for joint in product(*options):
                dest, weight = zip(*joint)
                if dest == state:
                    continue
                candidate = sum(weight) + value[dest]
                if candidate < best:
                    choices = []
                    best = candidate
                if candidate == best < inf:
                    choices.append((c, ids[dest]))
        value[state] = best
        index = ids[state]
        edges[index] = choices
        if best == stop < inf:
            finals.add(index)
    start = tuple(0 for _ in graphs)
    return value[start], Graph(edges, finals)


def word_graph(s):
    return Graph([[(c, i + 1)] for i, c in enumerate(s)] + [[]], {len(s)})


def clause_graph(n, literals):
    """Encode a single disjunction of numbered Boolean literals, including both signs."""
    if not literals or any(i < 0 or i >= n or not isinstance(bit, bool)
                           for i, bit in literals):
        raise ValueError('expected nonempty clause with valid coordinate indices')
    signals = set(literals)
    edges = [[] for _ in range(2 * (n + 1))]
    for i in range(n):
        for old in (False, True):
            for bit in (False, True):
                passed = old or (i, bit) in signals
                edges[2*i + old].append((str(int(bit)), 2*(i+1) + passed))
    return Graph(edges, {2*n + 1})
