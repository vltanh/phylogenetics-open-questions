"""Unit-cost softwired-parsimony approximation on a finite undirected graph.

No third-party dependencies. Returns an actual spanning tree, optimal state
assignments on that tree, and an integer interval containing both softwired
objectives. Taxon ambiguity sets and wildcard states are supported.
"""
from collections import defaultdict, deque


def edge(u, v):
    if u == v:
        raise ValueError("Loops are not phylogenetic edges")
    return tuple(sorted((u, v)))


def adjacency(vertices, edges):
    adj = {v: [] for v in vertices}
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    for v in adj:
        adj[v].sort()
    return adj


def spanning_tree(vertices, edges):
    vertices = tuple(sorted(vertices))
    if not vertices:
        raise ValueError("The graph must have at least one vertex")
    adj = adjacency(vertices, edges)
    seen, todo, tree = {vertices[0]}, deque([vertices[0]]), set()
    while todo:
        v = todo.popleft()
        for w in adj[v]:
            if w not in seen:
                seen.add(w)
                todo.append(w)
                tree.add(edge(v, w))
    if len(seen) != len(vertices):
        raise ValueError("The graph must be connected")
    return tree


def edge_blocks(vertices, edges):
    """Iterative Tarjan edge blocks, including one-edge bridge blocks.

    An explicit DFS stack avoids Python's recursion limit on long networks.
    """
    adj = adjacency(vertices, edges)
    discovered, low, stack, result = {}, {}, [], []
    tick = 0
    for root in sorted(vertices):
        if root in discovered:
            continue
        discovered[root] = low[root] = tick
        tick += 1
        frames = [(root, None, iter(adj[root]))]
        while frames:
            v, parent, neighbors = frames[-1]
            try:
                w = next(neighbors)
            except StopIteration:
                frames.pop()
                if parent is not None:
                    low[parent] = min(low[parent], low[v])
                    if low[v] >= discovered[parent]:
                        block, last = set(), edge(parent, v)
                        while True:
                            f = stack.pop()
                            block.add(f)
                            if f == last:
                                break
                        result.append(block)
                continue
            if w == parent:
                continue
            e = edge(v, w)
            if w not in discovered:
                stack.append(e)
                discovered[w] = low[w] = tick
                tick += 1
                frames.append((w, v, iter(adj[w])))
            elif discovered[w] < discovered[v]:
                stack.append(e)
                low[v] = min(low[v], discovered[w])
    return result


def level(vertices, edges):
    blocks = edge_blocks(vertices, edges)
    return max((len(b) - len({v for e in b for v in e}) + 1 for b in blocks), default=0)


def tree_parsimony(vertices, tree, allowed, states):
    """Sankoff recurrence specialized to unit costs: O(|V| |states|).

    allowed[v] is a nonempty subset of states, and an omitted vertex permits
    every state. Return both optimum and an attaining assignment.
    """
    vertices = tuple(sorted(vertices))
    states = tuple(states)
    if not states:
        raise ValueError("The state alphabet is empty")
    adj = adjacency(vertices, tree)
    root = vertices[0]
    parent, order = {root: None}, [root]
    for v in order:
        for w in adj[v]:
            if w != parent[v]:
                if w in parent:
                    raise ValueError("The selected graph has a cycle")
                parent[w] = v
                order.append(w)
    if len(order) != len(vertices):
        raise ValueError("The selected graph is disconnected")
    inf = len(vertices) + 1
    table = {}
    for v in reversed(order):
        mask = set(allowed.get(v, states))
        if not mask or not mask <= set(states):
            raise ValueError("Each allowed set must be a nonempty subset of states")
        vals = {a: 0 if a in mask else inf for a in states}
        for w in adj[v]:
            if parent.get(w) == v:
                best = min(table[w].values())
                for a in states:
                    vals[a] += min(table[w][a], 1 + best)
        table[v] = vals
    assignment = {root: min(states, key=lambda a: table[root][a])}
    for v in order[1:]:
        pa = assignment[parent[v]]
        assignment[v] = min(states, key=lambda a: table[v][a] + (a != pa))
    score = sum(assignment[u] != assignment[v] for u, v in tree)
    assert score == min(table[root].values())
    assert all(assignment[v] in allowed.get(v, states) for v in vertices)
    return score, assignment


def approximate(vertices, edges, characters, states=(0, 1), weights=None):
    """Each character is a map vertex -> allowed states; weights are integers."""
    vertices, edges = set(vertices), {edge(*e) for e in edges}
    states = tuple(states)
    tree = spanning_tree(vertices, edges)
    k = level(vertices, edges)
    weights = [1] * len(characters) if weights is None else list(weights)
    if len(weights) != len(characters) or any(type(w) is not int or w < 0 for w in weights):
        raise ValueError("Supply one nonnegative integral weight per character")
    evaluated = [tree_parsimony(vertices, tree, c, states) for c in characters]
    upper = sum(w * p for w, (p, _) in zip(weights, evaluated))
    return {"level": k, "lower": (upper + k) // (k + 1), "upper": upper,
            "spanning_tree": sorted(tree), "site_scores": [p for p, _ in evaluated],
            "assignments": [x for _, x in evaluated]}


def binary_ladder(k):
    """Cubic, single-blob sharp witness for every k >= 1.

    Leaves x_i and y_i are fixed to 1 and 0.  Corners have already been
    suppressed.  Two explicit spanning trees attain scores 1 and k+1.
    """
    if k < 1:
        raise ValueError("k must be positive")
    vertices, edges, labels = set(), set(), {}
    next_id = 0
    def nodes(n):
        nonlocal next_id
        result = list(range(next_id, next_id + n))
        next_id += n
        vertices.update(result)
        return result
    a, b, x, y = [nodes(k + 1) for _ in range(4)]
    u, v = nodes(k - 1), nodes(k - 1)
    top = [a[0], *u, a[k]]
    bottom = [b[0], *v, b[k]]
    top_rail = {edge(*z) for z in zip(top, top[1:])}
    bottom_rail = {edge(*z) for z in zip(bottom, bottom[1:])}
    spokes = {edge(u[i-1], a[i]) for i in range(1, k)} | {edge(v[i-1], b[i]) for i in range(1, k)}
    rungs = {edge(a[i], b[i]) for i in range(k + 1)}
    leaf_edges = {edge(a[i], x[i]) for i in range(k + 1)} | {edge(b[i], y[i]) for i in range(k + 1)}
    edges = top_rail | bottom_rail | spokes | rungs | leaf_edges
    labels = {**{z: {1} for z in x}, **{z: {0} for z in y}}
    good = top_rail | bottom_rail | spokes | {edge(a[0], b[0])} | leaf_edges
    bad = top_rail | spokes | rungs | leaf_edges
    return vertices, edges, labels, good, bad


def fan(q):
    if q < 1:
        raise ValueError("q must be positive")
    u, v = 0, 1
    mid = list(range(2, 2 + q))
    zero = list(range(2 + q, 2 + 2*q))
    one = list(range(2 + 2*q, 2 + 3*q))
    left = {edge(u, w) for w in mid}
    right = {edge(v, w) for w in mid}
    pendant = {edge(a, b) for a, b in zip(mid, zero)} | {edge(v, z) for z in one}
    return set(range(2 + 3*q)), left | right | pendant, {
        **{z: {0} for z in zero}, **{z: {1} for z in one}}, \
        left | {edge(v, mid[0])} | pendant, right | {edge(u, mid[0])} | pendant


if __name__ == "__main__":
    import json
    vertices, edges, allowed, good, bad = binary_ladder(5)
    print(json.dumps(approximate(vertices, edges, [allowed]), indent=2))
