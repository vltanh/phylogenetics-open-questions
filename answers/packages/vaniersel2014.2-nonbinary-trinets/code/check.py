"""Check the trinet collisions and enumerate small normalized DAGs."""

from itertools import combinations, product


def directions(vertices, arcs):
    children = {v: set() for v in vertices}
    parents = {v: set() for v in vertices}
    for u, v in arcs:
        children[u].add(v)
        parents[v].add(u)
    return children, parents


def reach(children, start):
    seen = {start}
    queue = [start]
    while queue:
        for child in children[queue.pop()] - seen:
            seen.add(child)
            queue.append(child)
    return seen


def dominators(root, vertices, parents):
    """The examples and exhaustive DAGs number all internal arcs forward."""
    result = {root: {root}}
    for v in sorted(vertices - {root}):
        result[v] = {v} | set.intersection(*(result[u] for u in parents[v]))
    return result


def lsa(candidates, selected):
    common = set.intersection(*(candidates[v] for v in selected))
    return max(common, key=lambda v: len(candidates[v]))


def blocks(vertices, arcs):
    """Undirected nontrivial biconnected vertex sets, by a low-link DFS."""
    neighbors = {v: set() for v in vertices}
    for u, v in arcs:
        neighbors[u].add(v)
        neighbors[v].add(u)
    time = {}
    pending = []
    result = []

    def visit(u, parent):
        time[u] = low = len(time)
        for v in neighbors[u] - {parent}:
            if v not in time:
                pending.append((u, v))
                low_v = visit(v, u)
                low = min(low, low_v)
                if low_v >= time[u]:
                    block = set()
                    edge = None
                    while edge != (u, v):
                        edge = pending.pop()
                        block.update(edge)
                    if len(block) >= 3:
                        result.append(block)
            elif time[v] < time[u]:
                low = min(low, time[v])
                pending.append((u, v))
        return low

    visit(min(vertices), None)
    return result


def stats(vertices, arcs, leaves):
    child, _ = directions(vertices, arcs)
    recoverable = True
    ranks = []
    for group in blocks(vertices, arcs):
        rank = sum(u in group and v in group for u, v in arcs) - len(group) + 1
        ranks.append(rank)
        exits = [(u, v) for u, v in arcs if u in group and v not in group]
        if len(exits) == 1 and leaves <= reach(child, exits[0][1]):
            recoverable = False
    return recoverable, ranks


def restrict(root, vertices, arcs, selected):
    child, parent = directions(vertices, arcs)
    source = lsa(dominators(root, vertices, parent), selected)
    keep = reach(child, source) & set.union(*(reach(parent, x) for x in selected))
    local = {(u, v) for u, v in arcs if {u, v} <= keep}
    while True:
        child, parent = directions(keep, local)
        middle = next((v for v in keep if len(child[v]) == len(parent[v]) == 1), None)
        if middle is None:
            return source, local
        u, = parent[middle]
        v, = child[middle]
        local.difference_update(((u, middle), (middle, v)))
        local.add((u, v))
        keep.remove(middle)


def family(leaves_count, prefix_count):
    # The final sink is assigned a smaller ID than any leaf.
    leaf_start = 3 * prefix_count + 1
    leaves = set(range(leaf_start, leaf_start + leaves_count))
    vertices = set(range(leaf_start)) | leaves
    arcs = {(3 * prefix_count, leaf) for leaf in leaves}
    for i in range(prefix_count):
        entry = 3 * i
        p, h, sink = entry + 1, entry + 2, entry + 3
        arcs.update(((entry, p), (entry, h), (p, h), (p, sink), (h, sink)))
    return vertices, arcs, leaves


def verify_family():
    checked = 0
    for n in range(3, 9):
        for count in range(7):
            vertices, arcs, leaves = family(n, count)
            recoverable, ranks = stats(vertices, arcs, leaves)
            assert recoverable and ranks == [2] * count
            expected_root = 3 * count
            assert len(vertices) == n + 1 + 3 * count
            for triple in combinations(sorted(leaves), 3):
                root, local = restrict(0, vertices, arcs, triple)
                assert root == expected_root and local == {(root, x) for x in triple}
                checked += 1
    return checked


def verify_small_graphs():
    checked = 0
    for n in range(4, 8):
        vertices = set(range(n))
        choices = [
            [set(parents) for size in range(1, v + 1) for parents in combinations(range(v), size)]
            for v in range(1, n)
        ]
        for parent_sets in product(*choices):
            arcs = {(u, v) for v, parents in enumerate(parent_sets, 1) for u in parents}
            child, parent = directions(vertices, arcs)
            leaves = {v for v in vertices if not child[v]}
            if len(leaves) < 3 or len(child[0]) < 2:
                continue
            if any(len(parent[v]) != 1 for v in leaves):
                continue
            if any(len(parent[v]) == len(child[v]) == 1 for v in vertices):
                continue
            recoverable, ranks = stats(vertices, arcs, leaves)
            split = lsa(dominators(0, vertices, parent), leaves) == 0
            separated = all(len(parent[v]) <= 1 or len(child[v]) == 1 for v in vertices)
            tree_child = all(not child[v] or any(len(parent[w]) == 1 for w in child[v])
                             for v in vertices)
            assert not split or recoverable
            if separated:
                assert recoverable == split
            if tree_child or max(ranks, default=0) <= 1:
                assert split
            if not split:
                d = lsa(dominators(0, vertices, parent), leaves)
                prefix = reach(parent, d)
                prefix_edges = {(u, v) for u, v in arcs if {u, v} <= prefix}
                _, prefix_ranks = stats(prefix, prefix_edges, {d})
                assert max(prefix_ranks, default=0) >= 2
            checked += 1
    return checked


if __name__ == "__main__":
    print(f"{verify_family()} trinet restrictions of 42 explicit prefix graphs")
    print(f"{verify_small_graphs()} normalized DAGs in exhaustive forward-arc enumeration")
