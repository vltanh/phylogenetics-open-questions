"""Independent circle-order, exact drawing, and binary minor checks."""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import sys

import networkx as nx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'algorithm'))
from galled import binary_galled, classification


def noncrossing(order, edges):
    position = {v: i for i, v in enumerate(order)}
    intervals = [tuple(sorted((position[u], position[v]))) for u, v in edges]
    return all(not (a < c < b < d or c < a < d < b)
               for (a, b), (c, d) in combinations(intervals, 2))


def circle_order_exists(n, edges):
    return any(noncrossing((0, *order), edges) for order in permutations(range(1, n)))


def check_drawing(net, drawing, n):
    positions = {int(v): tuple(map(Fraction, pair)) for v, pair in drawing['positions'].items()}
    root = net['root']
    arcs = net['arcs']
    assert set(positions) == {v for edge in arcs for v in edge}
    assert positions[root][1] < 0
    heights = {v: p[1] for v, p in positions.items()}
    assert all(heights[a] < heights[b] for a, b in arcs)
    assert len(set(positions.values())) == len(positions)
    eps = Fraction(1, 8*n)
    intervals = {c['reticulation']: tuple(map(Fraction, c['diameter']))
                 for c in drawing['upper_semicircles']}
    for r, (a, b) in intervals.items():
        assert positions[r] == ((a+b)/2, (b-a)/2)
    for parent, leaf in arcs:
        if leaf not in net['leaves']:
            continue
        u, start = positions[parent]
        v, stop = positions[leaf]
        assert stop - start == eps
        if parent in intervals:
            assert u == v
            for other, (left, right) in intervals.items():
                if other == parent or not left <= u <= right:
                    continue
                square_y = (u-left)*(right-u)
                assert square_y < start*start or square_y > stop*stop
        else:
            assert start == 0
            for left, right in intervals.values():
                low = max(min(u, v), left)
                high = min(max(u, v), right)
                if low > high:
                    continue
                if low == high == u and u in (left, right):
                    assert u == v
                    continue
                assert min((low-left)*(right-low), (high-left)*(right-high)) > eps*eps


def check_binary_minor(G):
    net, times = binary_galled(G)
    directed = nx.DiGraph(net['arcs'])
    threshold = 2 * len(G) + 2
    backbone = {v for v, t in times.items() if t < threshold}
    assert nx.is_connected(directed.subgraph(backbone).to_undirected())
    assert net['root'] in backbone
    assert all(directed.in_degree(v) == 1 or v == net['root'] for v in backbone)

    def donor_heads(v):
        if v not in backbone:
            yield v
        else:
            for child in directed.successors(v):
                yield from donor_heads(child)

    owners = {v: len(G) for v in backbone}
    for donor, head in zip(G, donor_heads(net['root']), strict=True):
        assert directed.in_degree(head) == 1
        v = head
        while True:
            assert v not in owners
            owners[v] = donor
            continuations = [w for w in directed.successors(v)
                             if directed.in_degree(w) == 1 and directed.out_degree(w)]
            if not continuations:
                break
            v, = continuations
    for r in directed:
        if directed.in_degree(r) == 2:
            a, b = (owners[v] for v in directed.predecessors(r))
            assert G.has_edge(a, b)
            owners[r] = a
    for owner in (*G.nodes, len(G)):
        nodes = [v for v, new in owners.items() if new == owner]
        assert nodes and nx.is_connected(directed.subgraph(nodes).to_undirected())
    contracted = {tuple(sorted((owners[a], owners[b]))) for a, b in net['arcs']
                  if a in owners and b in owners and owners[a] != owners[b]}
    expected = {tuple(sorted(edge)) for edge in G.edges}
    assert contracted == expected | {(v, len(G)) for v in G}


def run():
    for n in range(2, 6):
        candidates = list(combinations(range(n), 2))
        for mask in range(1 << len(candidates)):
            edges = [e for i, e in enumerate(candidates) if mask & (1 << i)]
            result = classification({'n': n, 'edges': edges}, draw=True)
            assert result['planar'] == circle_order_exists(n, edges)
            if result['upward_planar']:
                drawing = result['upward_drawing']
                assert noncrossing(drawing['donor_order'], edges)
                check_drawing(result['network'], drawing, n)
            G = nx.Graph()
            G.add_nodes_from(range(n))
            G.add_edges_from(edges)
            check_binary_minor(G)
    for n in (6, 7, 10):
        check_binary_minor(nx.complete_graph(n))
    print('Independent circle orders, exact drawing clearances, and binary cone minors passed.')


if __name__ == '__main__':
    run()
