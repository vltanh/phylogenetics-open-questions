"""Exhaust all switchings, compare two parsimony oracles, and test orchard reductions."""
from itertools import combinations, product
from reduction import build


def topological_order(network):
    pending = list(map(len, network.parents))
    queue = [v for v, degree in enumerate(pending) if degree == 0]
    assert len(queue) == 1
    for u in queue:
        for v in network.children[u]:
            pending[v] -= 1
            if pending[v] == 0:
                queue.append(v)
    assert len(queue) == len(pending)
    return queue


def check_structure(network, order, graph_case, stack_free):
    reachable = [set() for _ in order]
    for v in reversed(order):
        children = network.children[v]
        degrees = (len(network.parents[v]), len(children))
        assert degrees in {(0, 2), (1, 2), (2, 1), (1, 0)}
        assert (v in network.states) == (not children)
        if children and graph_case:
            assert any(len(network.parents[u]) == 1 for u in children)
            for u in children:
                assert not any(u in reachable[w] for w in children if w != u)
        for u in children:
            reachable[v].update(reachable[u], [u])

    retics = {v for v in order if len(network.parents[v]) == 2}
    if stack_free:
        for r in retics:
            assert not retics.intersection(network.children[r])
            assert any(u not in retics for v in network.parents[r]
                       for u in network.children[v] if u != r)

    # Horizontal arcs enter reticulations. Contract their undirected components,
    # then test that the directed strict inequalities between components are acyclic.
    component = {}
    for v in order:
        if v in component:
            continue
        queue = [v]
        component[v] = v
        for u in queue:
            adjacent = [w for w in network.children[u] if w in retics]
            if u in retics:
                adjacent.extend(network.parents[u])
            for w in adjacent:
                if w not in component:
                    component[w] = v
                    queue.append(w)
    predecessors = {k: set() for k in component.values()}
    for v in order:
        if v not in retics:
            predecessors[component[v]].update(component[u] for u in network.parents[v])
    while predecessors:
        sources = {k for k, p in predecessors.items() if not p}
        assert sources, "temporal inequalities have a strict cycle"
        predecessors = {k: p - sources for k, p in predecessors.items() if k not in sources}


def check_orchard(network):
    """Generic cherry/reticulated-cherry reduction, with no gadget IDs."""
    parents = {v: set(p) for v, p in enumerate(network.parents)}
    children = {v: set(c) for v, c in enumerate(network.children)}
    leaves = set(network.states)

    def suppress(v):
        grandparent, = parents.pop(v)
        child, = children.pop(v)
        children[grandparent].remove(v)
        children[grandparent].add(child)
        parents[child].remove(v)
        parents[child].add(grandparent)

    while len(leaves) > 1:
        for y in sorted(leaves):
            tree, = parents[y]
            if len(children[tree]) != 2:
                continue
            sibling, = children[tree] - {y}
            if sibling in leaves:
                leaves.remove(y)
                parents.pop(y)
                children.pop(y)
                children[tree].remove(y)
                if parents[tree]:
                    suppress(tree)
                else:
                    parents[sibling].remove(tree)
                    children.pop(tree)
                    parents.pop(tree)
                break
            if len(parents[sibling]) == 2 and children[sibling] <= leaves:
                children[tree].remove(sibling)
                parents[sibling].remove(tree)
                suppress(sibling)
                suppress(tree)
                break
        else:
            raise AssertionError("no available cherry reduction")
    assert len(children) == len(parents) == 1


def scores(network, order, selected):
    """Sankoff on the entire switching and Fitch on the pruned, suppressed tree."""
    costs = {}
    displayed = {}
    active = {}
    inf = len(order) + 1
    for v in reversed(order):
        children = [u for u in network.children[v] if selected.get(u, v) == v]
        active[v] = children
        if v in network.states:
            state = network.states[v]
            costs[v] = (inf, 0) if state else (0, inf)
            displayed[v] = (1 << state, 0)
            continue
        costs[v] = tuple(sum(min(costs[u][s], 1 + costs[u][1-s]) for u in children)
                         for s in (0, 1))
        live = [displayed[u] for u in children if u in displayed]
        if len(live) == 1:
            displayed[v] = live[0]  # suppress a unary vertex
        elif len(live) == 2:
            (left, a), (right, b) = live
            common = left & right
            displayed[v] = (common or left | right, a + b + (not common))
    root = order[0]
    score = min(costs[root])
    assert displayed[root][1] == score
    states = {root: int(costs[root][1] < costs[root][0])}
    for v in order:
        for u in active[v]:
            parent = states[v]
            states[u] = 1-parent if 1+costs[u][1-parent] < costs[u][parent] else parent
    assert all(states[v] == s for v, s in network.states.items())
    return score, states


def covers(edges, vertices):
    return all(any(v in vertices for v in edge) for edge in edges)


def check(n, rank, edges, stack_free):
    network = build(n, edges, stack_free)
    order = topological_order(network)
    check_structure(network, order, rank == 2, stack_free or rank == 2)
    check_orchard(network)
    tau = min(len(c) for size in range(n+1) for c in combinations(range(n), size)
              if covers(edges, c))
    retics = [v for v in order if len(network.parents[v]) == 2]
    best = len(order)
    for choices in product(*(network.parents[v] for v in retics)):
        score, states = scores(network, order, dict(zip(retics, choices)))
        cover = {v for v, ports in enumerate(network.ports) if any(states[p] for p in ports)}
        for edge in edges:
            if not cover.intersection(edge):
                cover.add(edge[0])
        assert covers(edges, cover) and 2*len(cover) <= score
        best = min(score, best)
    assert best == 2*tau
    return 2**len(retics)


if __name__ == '__main__':
    families = [
        (2, 2, False, 1), (2, 3, False, 3), (2, 4, False, 6),
        (3, 3, False, 1), (3, 4, False, 4), (4, 5, False, 2),
        (3, 4, True, 2), (4, 5, True, 1),
    ]
    for rank, n, stack_free, limit in families:
        edges = list(combinations(range(n), rank))
        instances = switches = 0
        for size in range(limit+1):
            for subset in combinations(edges, size):
                switches += check(n, rank, subset, stack_free)
                instances += 1
        print(f'rank {rank}, vertices {n}, auxiliary {stack_free}: '
              f'{instances} instances, {switches} switchings', flush=True)
