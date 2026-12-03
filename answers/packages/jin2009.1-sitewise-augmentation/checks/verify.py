"""Finite checks of the Vertex Cover reduction using actual site scores."""
from collections import defaultdict
from itertools import combinations, product


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def instance(n):
    """Ports 0,...,n include hub n. The root and all taxa have fresh indices."""
    repetitions = n * n + n + 2
    root = n + 1
    next_leaf = root + 1
    groups = {}
    parents = {port: root for port in range(n + 1)}
    for owner in range(root + 1):
        group = frozenset(range(next_leaf, next_leaf + repetitions))
        groups[owner] = group
        parents.update({leaf: owner for leaf in group})
        next_leaf += repetitions
    return root, groups, parents


def input_sites(n, edges):
    return [frozenset(topic) for u, v in edges for topic in ((u, v), (u, v, n))]


def cover_solution(n, edges, cover):
    order = [n] + [u for u in range(n) if u in cover] + [
        u for u in range(n) if u not in cover
    ]
    position = {u: i for i, u in enumerate(order)}
    directed_edges = set()
    for u, v in edges:
        if position[v] < position[u]:
            u, v = v, u
        directed_edges.add((u, v))
    return frozenset(directed_edges | {(n, v) for v in cover})


def acyclic(vertices, arcs):
    outgoing = defaultdict(list)
    degrees = dict.fromkeys(vertices, 0)
    for u, v in arcs:
        outgoing[u].append(v)
        degrees[v] += 1
    ready = [v for v, degree in degrees.items() if degree == 0]
    seen = 0
    while ready:
        u = ready.pop()
        seen += 1
        for v in outgoing[u]:
            degrees[v] -= 1
            if degrees[v] == 0:
                ready.append(v)
    return seen == len(degrees)


def valid(root, parents, extra):
    vertices = [root, *parents]
    vertical = [(p, v) for v, p in parents.items()]
    if not acyclic(vertices, vertical + list(extra)):
        return False
    representative = {vertex: vertex for vertex in vertices}

    def find(v):
        while representative[v] != v:
            v = representative[v]
        return v

    for u, v in extra:
        representative[find(v)] = find(u)
    classes = {find(v) for v in vertices}
    return acyclic(classes, [(find(u), find(v)) for u, v in vertical])


def children_of_switchings(root, parents, extra):
    options = {v: [p] for v, p in parents.items()}
    for u, v in extra:
        options[v].append(u)
    for chosen in product(*options.values()):
        children = {v: [] for v in [root, *parents]}
        for v, p in zip(options, chosen):
            children[p].append(v)
        yield children


def sankoff(root, children, leaf_states):
    """Independent unit-cost two-state tree optimum for a prescribed site."""
    infinity = len(children) + 1

    def costs(node):
        subtrees = [costs(child) for child in children[node]]
        return tuple(
            (infinity if node in leaf_states and leaf_states[node] != state else 0)
            + sum(min(left + state, right + 1 - state) for left, right in subtrees)
            for state in range(2)
        )

    return min(costs(root))


def site_states(groups, topic):
    return {
        leaf: int(owner in topic)
        for owner, leaves in groups.items()
        for leaf in leaves
    }


def attainable_topics(root, groups, parents, extra, topics):
    """Use leaf descendant sets in each actual switching to detect one change."""
    taxa = set().union(*groups.values())
    targets = {topic: frozenset().union(*(groups[u] for u in topic)) for topic in topics}
    attained = set()
    for children in children_of_switchings(root, parents, extra):
        clusters = set()

        def visit(node):
            labels = {node} if node in taxa else set()
            for child in children[node]:
                labels.update(visit(child))
            clusters.add(frozenset(labels))
            return labels

        assert visit(root) == taxa
        attained.update(
            topic for topic, labels in targets.items()
            if labels in clusters or taxa - labels in clusters
        )
    return attained


def projected_pairs(groups, extra):
    owner = {leaf: group for group, leaves in groups.items() for leaf in leaves}
    owner.update({group: group for group in groups})
    return {frozenset((owner[u], owner[v])) for u, v in extra if owner[u] != owner[v]}


def extract_cover(n, edges, projected):
    edge_pairs = {frozenset(edge) for edge in edges}
    assert edge_pairs <= projected
    cover = {u for u in range(n) if frozenset((n, u)) in projected}
    assert all(u in cover or v in cover for u, v in edges)
    assert len(cover) + len(edges) <= len(projected)
    return cover


def exhaust_port_networks():
    n = 3
    root, groups, parents = instance(n)
    original_edges = tuple(combinations(range(n), 2))
    graphs = list(subsets(original_edges))
    all_topics = set(input_sites(n, original_edges))
    port_arcs = [(u, v) for u in range(n + 1) for v in range(n + 1) if u != v]
    models = 0
    best = {edges: float("inf") for edges in graphs}

    for augmentation in subsets(port_arcs):
        extra = frozenset(augmentation)
        if not valid(root, parents, extra):
            continue
        models += 1
        attainable = attainable_topics(root, groups, parents, extra, all_topics)
        for edges in graphs:
            if set(input_sites(n, edges)) <= attainable:
                cover = extract_cover(n, edges, projected_pairs(groups, extra))
                assert len(cover) + len(edges) <= len(extra)
                best[edges] = min(best[edges], len(extra))

    comparisons = 0
    for edges in graphs:
        covers = [set(c) for c in subsets(range(n)) if all(set(e) & set(c) for e in edges)]
        assert best[edges] == len(edges) + min(map(len, covers))
        for cover in covers:
            extra = cover_solution(n, edges, cover)
            assert len(extra) == len(edges) + len(cover) and valid(root, parents, extra)
            switchings = list(children_of_switchings(root, parents, extra))
            for topic in input_sites(n, edges):
                site = site_states(groups, topic)
                assert min(sankoff(root, switching, site) for switching in switchings) == 1
                comparisons += 1
    return models, len(graphs), comparisons


def exhaust_leaf_targets():
    n = 2
    root, groups, parents = instance(n)
    edges = ((0, 1),)
    topics = set(input_sites(n, edges))
    ports = tuple(range(n + 1))
    possible = tuple((u, v) for u in ports for v in parents if u != v and u != parents[v])
    assert acyclic([root, *parents], [(p, v) for v, p in parents.items()] +
                   [(0, min(groups[1])), (1, min(groups[0]))])
    assert not valid(root, parents, {(0, min(groups[1])), (1, min(groups[0]))})

    models = 0
    feasible = 0
    for size in range(3):
        for augmentation in combinations(possible, size):
            extra = frozenset(augmentation)
            if not valid(root, parents, extra):
                continue
            models += 1
            if attainable_topics(root, groups, parents, extra, topics) != topics:
                continue
            feasible += 1
            assert size == 2
            cover = extract_cover(n, edges, projected_pairs(groups, extra))
            assert len(cover) == 1
    assert feasible > 0
    return models, feasible


if __name__ == "__main__":
    models, graphs, scores = exhaust_port_networks()
    mixed, feasible = exhaust_leaf_targets()
    print(f"{models} temporal port networks, all {graphs} three-vertex graphs, and {scores} Sankoff scores")
    print(f"{mixed} valid augmentations allowing leaf targets; {feasible} attain both sites at size two")
