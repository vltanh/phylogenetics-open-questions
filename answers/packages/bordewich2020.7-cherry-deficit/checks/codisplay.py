"""Binary tree-child co-display by completion of the graph of requested cherries.

Trees are integer leaf labels or nested pairs. A result maps each taxon to a
tuple of receiving taxa in top-down order along its path. This is the explicit
singleton-component encoding of the constructed network.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations


def pair(a, b):
    return tuple(sorted((a, b)))


def tree_info(tree):
    if isinstance(tree, int):
        return {tree}, set()
    a, b = tree
    left, first = tree_info(a)
    right, second = tree_info(b)
    if left & right:
        raise ValueError("labels must appear exactly once in each input tree")
    cherries = first | second
    if isinstance(a, int) and isinstance(b, int):
        cherries.add(pair(a, b))
    return left | right, cherries


def degeneracy_order(taxa, edges):
    neighbours = {v: set() for v in taxa}
    for a, b in edges:
        neighbours[a].add(b)
        neighbours[b].add(a)
    removals = []
    pending = [v for v in taxa if len(neighbours[v]) <= 2]
    while pending:
        v = pending.pop()
        if v not in neighbours:
            continue
        for w in neighbours.pop(v):
            neighbours[w].remove(v)
            if len(neighbours[w]) == 2:
                pending.append(w)
        removals.append(v)
    return None if neighbours else removals[::-1]


def cherry_network(taxa, edges):
    """Return a network displaying every edge as a cherry in some switching."""
    order = degeneracy_order(taxa, edges)
    if order is None:
        return None
    incoming = {v: set() for v in taxa}
    rank = {v: i for i, v in enumerate(order)}
    for a, b in edges:
        u, v = sorted((a, b), key=rank.get)
        incoming[v].add(u)
    paths = {v: [] for v in order}
    for i in range(len(order)-1, 1, -1):
        v = order[i]
        parents = incoming[v].copy()
        for u in order[:2]:
            if len(parents) < 2:
                parents.add(u)
        for u in parents:
            paths[u].append(v)
    if len(order) > 1:
        first, second = order[:2]
        paths[first] = [second, *paths[first], second]
    return paths


def orient_components(taxa, edges, root):
    """Acyclic orientation of the multigraph with the specified indegrees."""
    need = {v: (0 if v == root else 2) for v in taxa}
    neighbours = {v: Counter() for v in taxa}
    arcs = {v: Counter() for v in taxa}
    for (a, b), count in edges.items():
        neighbours[a][b] += count
        neighbours[b][a] += count
    pending = [root]
    order = []
    while pending:
        u = pending.pop()
        order.append(u)
        for v, count in neighbours[u].items():
            del neighbours[v][u]
            need[v] -= count
            if need[v] < 0:
                return None
            if need[v] == 0:
                pending.append(v)
            arcs[u][v] = count
    return (order, arcs) if len(order) == len(taxa) else None


def lineage_strings(tree, order):
    """At each fork the lowest-ranked descendant continues its current path."""
    rank = {v: i for i, v in enumerate(order)}
    rows = {v: [] for v in order}
    def visit(node):
        if isinstance(node, int):
            return node
        left, right = visit(node[0]), visit(node[1])
        donor, receiver = sorted((left, right), key=rank.get)
        rows[donor].append(receiver)
        return donor
    visit(tree)
    return {v: row[::-1] for v, row in rows.items()}


def topological(nodes, arcs):
    predecessors = {v: set() for v in nodes}
    children = {v: set() for v in nodes}
    for u, v in arcs:
        predecessors[v].add(u)
        children[u].add(v)
    remaining = {v: len(ps) for v, ps in predecessors.items()}
    pending = [v for v in nodes if remaining[v] == 0]
    order = []
    while pending:
        u = pending.pop()
        order.append(u)
        for v in children[u]:
            remaining[v] -= 1
            if remaining[v] == 0:
                pending.append(v)
    return (order, predecessors) if len(order) == len(nodes) else None


def path_slots(strings, quotas):
    """Exact row extension with fixed multiplicities one or two per symbol."""
    if any(x not in quotas for row in strings for x in row):
        return None
    # Singleton symbols are shared. Occurrences of doubled symbols start private.
    nodes = {(v, -1) for v in quotas if quotas[v] == 1}
    edges = set()
    for i, row in enumerate(strings):
        events = [(v, -1 if quotas[v] == 1 else i) for v in row]
        nodes.update(events)
        edges.update(zip(events, events[1:]))
    topology = topological(nodes, edges)
    if topology is None:
        return None
    order, predecessors = topology
    special = [(v, j) for v in quotas if quotas[v] == 2 for j in (0, 1)]
    for arranged in permutations(special):
        # Interchange of the two names for a symbol yields identical alternatives.
        positions = {event: i for i, event in enumerate(arranged)}
        if any(positions[(v, 0)] > positions[(v, 1)] for v, j in special if j == 0):
            continue
        stages = {}
        for event in order:
            v, tree = event
            lower = max((stages[p] + int(p[1] != -1 or tree != -1)
                         for p in predecessors[event]), default=0)
            if tree == -1:
                stage = lower + lower % 2
            else:
                allowed = [2*positions[(v, j)]+1 for j in (0, 1)]
                stage = next((s for s in allowed if s >= lower), 2*len(arranged)+1)
            if stage > 2*len(arranged):
                break
            stages[event] = stage
        else:
            result = []
            for gap in range(len(arranged)+1):
                result.extend(v for v, i in order if i == -1 and stages[(v, i)] == 2*gap)
                if gap < len(arranged):
                    result.append(arranged[gap][0])
            return result
    return None


def codisplay(trees):
    """Return all paths of a binary witness or None. Leaf labels are integers."""
    if not trees:
        raise ValueError("expected a nonempty list of trees")
    taxa, _ = tree_info(trees[0])
    cherries = set()
    for tree in trees:
        labels, needed = tree_info(tree)
        if labels != taxa:
            raise ValueError("input trees must share their leaf set")
        cherries.update(needed)
    if len(taxa) == 1:
        return {next(iter(taxa)): []}
    if degeneracy_order(taxa, cherries) is None:
        return None
    budget = 2*(len(taxa)-1)-len(cherries)
    for extra in combinations_with_replacement(combinations(sorted(taxa), 2), budget):
        edges = Counter(cherries)
        edges.update(extra)
        if max(edges.values()) > 2:
            continue
        for root in taxa:
            result = orient_components(taxa, edges, root)
            if result is None:
                continue
            order, arcs = result
            rows = [lineage_strings(tree, order) for tree in trees]
            paths = {}
            for donor in order:
                slots = path_slots([r[donor] for r in rows], arcs[donor])
                if slots is None:
                    break
                paths[donor] = slots
            else:
                return paths
    return None
