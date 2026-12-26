"""Check the DMC ordering identity against reverse neighborhood merges."""

from itertools import combinations, permutations, product
from random import Random


def leaves(node):
    if isinstance(node, int):
        return (node,)
    return leaves(node[0]) + leaves(node[1])


def internal_nodes(tree):
    if isinstance(tree, int):
        return []
    return [tree, *internal_nodes(tree[0]), *internal_nodes(tree[1])]


def extensions(nodes):
    if not nodes:
        yield ()
        return
    children = {child for node in nodes for child in node}
    for node in nodes:
        if node not in children:
            for tail in extensions([other for other in nodes if other != node]):
                yield (node, *tail)


def edge(x, y):
    return (x, y) if x < y else (y, x)


def reverse_losses(order, observed):
    # Reconstruct each ancestral graph by merging terminal siblings in reverse
    # chronological order. Count a loss for each nonsibling private neighbor.
    adj = {leaf: set() for node in order for leaf in leaves(node)}
    for u, v in observed:
        adj[u].add(v)
        adj[v].add(u)
    losses = 0
    for node in reversed(order):
        x, y = node
        nx, ny = adj.pop(x), adj.pop(y)
        nx.discard(y)
        ny.discard(x)
        losses += len(nx ^ ny)
        adj[node] = nx | ny
        for v in adj[node]:
            adj[v].discard(x)
            adj[v].discard(y)
            adj[v].add(node)
    return losses


def preference_masks(nodes, bits):
    def block(x, y):
        return sum(bits[edge(u, v)] for u in leaves(x) for v in leaves(y))

    for x, y in combinations(nodes, 2):
        if set(leaves(x)).isdisjoint(leaves(y)):
            yield x, y, [block(a, b) for a in x for b in y]


def baseline_masks(roots, bits):
    # Before any optional refinements, the outside clades consist of the
    # other roots and the siblings along the path down to the split.
    def visit(node, outside):
        if isinstance(node, int):
            return
        for other in outside:
            yield tuple(sum(bits[edge(x, y)] for x in leaves(child) for y in leaves(other))
                        for child in node)
        left, right = node
        yield from visit(left, outside + [right])
        yield from visit(right, outside + [left])

    for root in roots:
        yield from visit(root, [other for other in roots if other != root])


def explicit_baseline(mask, root_terms, masks):
    base = sum(bool(mask & a) != bool(mask & b) for a, b in root_terms)
    for _, _, cells in masks:
        pattern = sum((1 << i) for i, cell in enumerate(cells) if mask & cell)
        if pattern in (6, 9):
            base += 2
        elif pattern.bit_count() == 3:
            base += 1
    return base


def preferences(observed_mask, masks):
    arcs = set()
    for x, y, cells in masks:
        pattern = sum((1 << i) for i, c in enumerate(cells) if observed_mask & c)
        if pattern in (3, 12):
            arcs.add((x, y))
        if pattern in (5, 10):
            arcs.add((y, x))
    return arcs


def backward(order, arcs):
    pos = {v: i for i, v in enumerate(order)}
    return sum(pos[u] > pos[v] for u, v in arcs)


def test_six_leaves():
    roots = [((0, 1), (2, 3)), (4, 5)]
    nodes = sum((internal_nodes(root) for root in roots), [])
    orders = list(extensions(nodes))
    bits = {e: 1 << i for i, e in enumerate(combinations(range(6), 2))}
    cross = sum(bits[u, v] for u in range(4) for v in (4, 5))
    masks = list(preference_masks(nodes, bits))
    root_terms = list(baseline_masks(roots, bits))
    graphs = 0
    for observed_mask in range(1 << len(bits)):
        if not observed_mask & cross:
            continue  # The prescribed seed must have an edge.
        obs = [e for e, bit in bits.items() if bit & observed_mask]
        arcs = preferences(observed_mask, masks)
        reference = explicit_baseline(observed_mask, root_terms, masks)
        for order in orders:
            assert reverse_losses(order, obs) == reference + backward(order, arcs)
        graphs += 1
    print(f"DMC: {graphs:,} six-leaf graphs, all {len(orders)} eligible orders each.")


def test_guarded_cycle():
    families = [(4*i, 4*i+1) for i in range(4)]
    slots = [(f, (f[1]+1, f[1]+2)) for f in families]
    roots = [(slots[0], slots[2]), (slots[1], slots[3])]
    nodes = sum((internal_nodes(root) for root in roots), [])
    cycle = {(families[i], families[(i+1) % 4]) for i in range(4)}
    obs = {edge(x,y) for x,y in product(leaves(roots[0]), leaves(roots[1]))}
    for u, v in cycle:
        obs.difference_update(edge(u[0], y) for y in v)
    bits = {e: 1 << i for i, e in enumerate(combinations(range(16), 2))}
    arcs = preferences(sum(bits[e] for e in obs), preference_masks(nodes, bits))
    assert arcs == cycle
    fixed = [node for node in nodes if node not in families]
    costs = [reverse_losses((*fixed,*pi), obs) for pi in permutations(families)]
    assert min(costs) == 5 and max(costs) == 7
    rng = Random(2026)
    for _ in range(500):
        remaining = nodes[:]
        order = []
        while remaining:
            children = {child for node in remaining for child in node}
            v = rng.choice([node for node in remaining if node not in children])
            order.append(v)
            remaining.remove(v)
        assert reverse_losses(order, obs) == 4 + backward(order, cycle)
    print("DMC: guarded four-cycle has optimum 5 on two perfect eight-leaf trees.")


if __name__ == "__main__":
    test_six_leaves()
    test_guarded_cycle()
