"""Audit the explicit witnesses using all-pairs closure and vertex blocks."""
from itertools import combinations, product

from witnesses import pair, tripod


def distances(adjacency):
    order = len(adjacency)
    matrix = [[0 if u == v else 1 if v in adjacency[u] else order + 1
               for v in range(order)] for u in range(order)]
    for k in range(order):
        for u in range(order):
            for v in range(order):
                matrix[u][v] = min(matrix[u][v], matrix[u][k] + matrix[k][v])
    return matrix


def blocks(adjacency):
    """Yield the edge sets of maximal vertex blocks by depth-first low links."""
    index = {}
    stack = []

    def visit(u, parent):
        low = index[u] = len(index)
        for v in sorted(adjacency[u] - {parent}):
            if v not in index:
                stack.append((u, v))
                child = yield from visit(v, u)
                low = min(low, child)
                if child >= index[u]:
                    block = []
                    while (edge := stack.pop()) != (u, v):
                        block.append(edge)
                    yield block + [edge]
            elif index[v] < index[u]:
                stack.append((u, v))
                low = min(low, index[v])
        return low

    yield from visit(0, None)
    assert len(index) == len(adjacency) and not stack


def rank_two_profiles(graph):
    profiles = []
    for block in blocks(graph.adj):
        within = {u: set() for e in block for u in e}
        for u, v in block:
            within[u].add(v)
            within[v].add(u)
        rank = len(block) - len(within) + 1
        assert rank in (0, 1, 2)
        if rank != 2:
            continue
        a, b = sorted(v for v, row in within.items() if len(row) == 3)
        strands = []
        for u in within[a]:
            previous, ports = a, []
            while u != b:
                ports.append(u)
                successor, = within[u] - {previous}
                previous, u = u, successor
            strands.append(ports)
        assert len({v for strand in strands for v in strand}) == len(within) - 2
        for v in (v for strand in strands for v in strand):
            exterior, = graph.adj[v] - within[v]
            assert exterior not in within
        profiles.append(tuple(sorted(map(len, strands))))
    return sorted(profiles)


def shortest_cycle_through(graph, v):
    neighbors = graph.adj[v]
    delete_v = [row - {v} if u != v else set() for u, row in enumerate(graph.adj)]
    matrix = distances(delete_v)
    return min(2 + matrix[x][y] for x, y in combinations(neighbors, 2))


def check(graph, sizes, expected_profiles, swapped):
    assert len(graph.leaves) == len(set(graph.leaves)) == sum(sizes)
    assert all(len(row) == (1 if v in graph.leaves else 3)
               for v, row in enumerate(graph.adj))
    assert rank_two_profiles(graph) == expected_profiles
    # The socket lengths depend only on the position within a chain. A bridge
    # to a central port and the central theta are included for a tripod.
    matrix = distances(graph.adj)
    labels = [(group, k, i) for group, k in enumerate(sizes) for i in range(1, k + 1)]
    for u, (g, k, i) in zip(graph.leaves, labels):
        for v, (h, l, j) in zip(graph.leaves, labels):
            if g == h:
                expected = 0 if i == j else 2 + abs(i - j)
            else:
                socket_sum = 2 + min(i, k + 1 - i) + min(j, l + 1 - j)
                expected = socket_sum + (2 if len(sizes) == 2 else 4)
            assert matrix[u][v] == expected
    v, = graph.adj[graph.leaves[0]]
    in_theta = swapped if len(sizes) == 3 else not swapped
    assert shortest_cycle_through(graph, v) == sizes[0] + 1 + in_theta


def run():
    for sizes in product((2, 3), repeat=2):
        check(pair(*sizes, False), sizes, [(0, 1, sizes[0])], False)
        check(pair(*sizes, True), sizes, [(0, 1, sizes[1])], True)
    for sizes in product((2, 3), repeat=3):
        check(tripod(sizes, False), sizes, [(1, 1, 1)], False)
        check(tripod(sizes, True), sizes, sorted((0, 1, k) for k in sizes), True)
    print('All-pairs distances, biconnected blocks, and fixed-label cycle invariants passed.')


if __name__ == '__main__':
    run()
