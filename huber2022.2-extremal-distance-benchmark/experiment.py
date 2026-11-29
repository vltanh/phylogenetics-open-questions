"""Controlled reconstruction of unrooted binary level-two graphs."""
from collections import Counter, defaultdict
from itertools import combinations, repeat
from math import comb, prod
from pathlib import Path
from random import Random
from time import perf_counter_ns
import sys

import networkx as nx

NOTES = Path(__file__).resolve().parent.parent
for project in ("vaniersel2020.5-path-multiplicity-reconstruction", "huber2022.1-level-two-distance-reconstruction",
                "huber2022.3-macaron-suppression"):
    sys.path.insert(0, str(NOTES / project))
from normalize import normalize
from reconstruct import accepted, edge, rooted_splits
from reconstruction import Compressed, shore, split_key

MODES = ("extrema", "histogram", "occurrences")
CASES = [(family, n) for family in ("tree", "single-theta") for n in (8, 16, 32, 48)]
CASES += [("reduced-chain", b) for b in (2, 4, 6, 8, 9, 10)]
CASES += [("diamond-chain", t) for t in (1, 3, 5, 7, 9, 10)]
CASES += [("mixed", t) for t in (1, 3, 5, 7, 9)]


def pair(x, y):
    return (x, y) if x < y else (y, x)


def host(family, size):
    graph = nx.Graph()
    if family == "tree":
        n = size
        def grow(tips):
            if len(tips) == 1:
                return tips[0]
            root = ("tree", tips[0], len(tips))
            middle = len(tips) // 2
            graph.add_edges_from([(root, grow(tips[:middle])), (root, grow(tips[middle:]))])
            return root
        middle = n // 2
        graph.add_edge(grow(list(range(middle))), grow(list(range(middle, n))))
    elif family == "single-theta":
        n = size
        for i in range(3):
            leaves = list(range(i, n, 3))
            ports = [("port", j) for j in leaves]
            nx.add_path(graph, [("pole", 0), *ports, ("pole", 1)])
            graph.add_edges_from(zip(ports, leaves))
    elif family == "reduced-chain":
        n = size + 2
        unused = iter(range(n))
        previous = None
        for b in range(size):
            ports = [("port", b, j) for j in range(3)]
            for j in range(2):
                graph.add_edges_from((("pole", b, j), v) for v in ports)
            graph.add_edge(ports[0], next(unused) if previous is None else previous)
            graph.add_edge(ports[1], next(unused))
            previous = ports[2]
        graph.add_edge(previous, next(unused))
    else:
        if family == "diamond-chain":
            n, a, b = 2, 0, 1
            graph.add_edge(a, b)
        elif family == "mixed":
            n, a, b = 4, "a", "b"
            graph.add_edges_from([(0,a), (1,a), (a,b), (b,2), (b,3)])
        else:
            raise ValueError(family)
        graph = nx.Graph(Compressed(nx.to_dict_of_lists(graph), [(a, b, size)]).expand())
    labels = list(range(n))
    Random(297).shuffle(labels)
    return nx.relabel_nodes(graph, dict(enumerate(labels))), n


def factors(graph, n):
    """Literal path lengths inside each traversed block, common to all encoders."""
    incidence = nx.Graph()
    local = []
    for k, edges in enumerate(nx.biconnected_component_edges(graph)):
        block = nx.Graph(edges)
        local.append(block)
        incidence.add_edges_from((("b", k), ("v", v)) for v in block)
    cache = {}
    entries = {}
    for x, y in combinations(range(n), 2):
        route = nx.shortest_path(incidence, ("v", x), ("v", y))
        terms = []
        for i in range(1, len(route), 2):
            k = route[i][1]
            u, v = route[i-1][1], route[i+1][1]
            key = k, frozenset((u, v))
            if key not in cache:
                cache[key] = tuple(sorted(len(p)-1 for p in nx.all_simple_paths(local[k], u, v)))
            terms.append(cache[key])
        entries[x, y] = terms
    return entries


def encode(terms, n, mode):
    """Make the native representation and its indexed minimum and maximum."""
    low, high = ([[0]*n for _ in range(n)] for _ in range(2))
    cells = {}
    for (x, y), factors_ in terms.items():
        if mode == "extrema":
            a = sum(f[0] for f in factors_)
            b = sum(f[-1] for f in factors_)
        elif mode == "histogram":
            p = {0: 1}
            for f in factors_:
                out = defaultdict(int)
                for i, count in p.items():
                    for j in f:
                        out[i+j] += count
                p = out
            cells[x, y] = tuple(sorted(p.items()))
            a, b = cells[x, y][0][0], cells[x, y][-1][0]
        elif mode == "occurrences":
            lengths = [0]
            for f in factors_:
                lengths = [i+j for i in lengths for j in f]
            lengths.sort()
            cells[x, y] = tuple(lengths)
            a, b = lengths[0], lengths[-1]
        else:
            raise ValueError(mode)
        low[x][y] = low[y][x] = a
        high[x][y] = high[y][x] = b
    return low, high, cells


def quotient(cell, divisor, mode):
    """Exact nonnegative quotient, with an order-preserving monomial shortcut."""
    start, lead = divisor[0]
    if len(divisor) == 1 and lead == 1:
        if mode == "occurrences":
            return tuple(i-start for i in cell)
        return tuple((i-start, c) for i, c in cell)
    rem = dict(cell) if mode == "histogram" else Counter(cell)
    q = []
    for i in range(min(rem)-start, max(rem)-divisor[-1][0]+1):
        count, remainder = divmod(rem.get(i+start, 0), lead)
        if remainder or count < 0:
            raise ValueError("nonintegral or negative quotient")
        if count:
            q.append((i, count))
            for j, c in divisor:
                rem[i+j] = rem.get(i+j, 0)-count*c
    if not q or any(rem.values()):
        raise ValueError("inexact quotient")
    if mode == "histogram":
        return tuple(q)
    return tuple(i for i, count in q for _ in repeat(None, count))


def reconstruct(prepared, mode, audit=None):
    low, high, initial = prepared
    n = len(low)
    cells = initial.copy()
    start = perf_counter_ns()
    short, counts = normalize(low)
    clusters = rooted_splits(short)
    active, owner, records = set(range(n)), list(range(n)), []
    selection = perf_counter_ns() - start
    begin = perf_counter_ns()
    upper = [row.copy() for row in high]
    def divide(key, newkey, divisor, lo, hi):
        if mode != "extrema":
            old = cells[key]
            new = quotient(old, divisor, mode)
            cells[newkey] = new
            if audit is not None:
                assert mode == "histogram"
                assert (new[0][0], new[-1][0]) == (lo, hi)
                audit['occ_read'] += sum(c for _, c in old)
                audit['occ_written'] += sum(c for _, c in new)
                audit['bins_read'] += len(old)
                audit['bins_written'] += len(new)
                audit['updates'] += 1

    for x, y in combinations(range(n), 2):
        t = (low[x][y] - short[x][y]) // 3
        if t:
            upper[x][y] = upper[y][x] = high[x][y]-4*t
            divisor = tuple((3*t+j, (1 << t)*comb(t, j)) for j in range(t+1)) if mode != "extrema" else ()
            divide((x, y), (x, y), divisor, short[x][y], upper[x][y])
    lo, hi = ({(x,y): D[x][y] for x in active for y in active} for D in (short,upper))
    updates = perf_counter_ns()-begin
    for step, cluster in enumerate(clusters, n):
        start = perf_counter_ns()
        tips = sorted({owner[x] for x in cluster})
        others = active.difference(tips)
        graph, socket, residual = accepted(tips, others, lo, hi, step)
        # Same local arm enumeration in all three modes to isolate state updates.
        stack = [(tips[0], frozenset({tips[0]}), 0)]
        lengths = Counter()
        while stack:
            u, visited, length = stack.pop()
            if u == socket:
                lengths[length] += 1
            else:
                stack.extend((v, visited | {v}, length+1) for v in graph[u] if v not in visited)
        arm = tuple(sorted(lengths.items()))
        selection += perf_counter_ns()-start
        begin = perf_counter_ns()
        for z in others:
            divide(pair(tips[0], z), pair(step, z), arm, residual[0][z], residual[1][z])
        for x in tips:
            for z in active:
                for matrix in (lo, hi):
                    matrix.pop((x,z), None)
                    matrix.pop((z,x), None)
                if mode != "extrema":
                    cells.pop(pair(x,z), None)
        for matrix, residuals in zip((lo, hi), residual):
            matrix[step,step] = 0
            for z in others:
                matrix[step,z] = matrix[z,step] = residuals[z]
        active.difference_update(tips)
        active.add(step)
        for x in cluster:
            owner[x] = step
        records.append((step, graph, socket))
        updates += perf_counter_ns()-begin
    start = perf_counter_ns()
    a,b = active
    if (lo[a,b], hi[a,b]) != (1,1):
        raise ValueError("terminal pair does not induce one edge")
    if mode != "extrema":
        expected = ((1,1),) if mode == "histogram" else (1,)
        if cells != {pair(a,b):expected}:
            raise ValueError("nontrivial terminal histogram")
    result = defaultdict(set)
    edge(result, a, b)
    for step, graph, socket in reversed(records):
        neighbor, = result.pop(step)
        result[neighbor].remove(step)
        for v, adj in graph.items():
            result[v].update(adj)
        edge(result, socket, neighbor)
    runs = {split:t for split,t in counts.items() if t}
    locations = []
    if runs:
        taxa = set(range(n))
        for a,b in nx.bridges(nx.Graph(result)):
            side = shore(result, a,b)
            key = split_key(taxa & side, taxa)
            if key in runs:
                locations.append((a,b,runs.pop(key)))
        if runs:
            raise ValueError("could not locate a positive run")
    literal = Compressed(result, locations).expand()
    assembly = perf_counter_ns()-start
    return literal, (selection, updates, assembly)


def isomorphic(graph, other, n):
    other = nx.Graph(other)
    graph = graph.copy()
    for g in (graph, other):
        for x in range(n):
            g.nodes[x]["taxon"] = x
    return nx.is_isomorphic(graph, other, node_match=nx.algorithms.isomorphism.categorical_node_match("taxon",None))
