"""Literal checks for the degree/sparsity and cycle-port structural lemmas."""
from collections import Counter
import json

from network import adjacency, blocks, components, cut_split, edge, validate
from verify import cycle_star, expansions, graph, rooted


def check_sparsity_and_small_boundaries(n, edges, counts):
    adj = adjacency(edges)
    vertices = sorted(adj)
    for mask in range(1, 1 << len(vertices)):
        chosen = {v for i, v in enumerate(vertices) if mask & (1 << i)}
        internal = {e for e in edges if set(e) <= chosen}
        boundary = {e for e in edges if len(set(e) & chosen) == 1}
        degree_sum = sum(len(adj[v]) for v in chosen)
        assert degree_sum == 2 * len(internal) + len(boundary)
        assert 2 * len(internal) + 3 <= 3 * len(chosen)
        if len(boundary) <= 2:
            assert chosen & set(range(n))
            counts['small_boundaries_with_labels'] += 1
        counts['vertex_sets_checked'] += 1


def check_bridge_shores(n, edges, counts):
    adj = adjacency(edges)
    bridges = {e for e in edges if len(components(adj, {e})) > 1}
    shores = [cut_split(n, adj, {e}) for e in sorted(bridges)]
    assert None not in shores
    assert len(set(shores)) == len(shores)
    counts['distinct_bridge_shores'] += len(shores)
    return bridges


def check_ports(n, edges, counts):
    edges, adj, _, optional = validate(n, edges, canonical=True)
    for block in blocks(edges):
        if len(block) == 1:
            continue
        ba = adjacency(block)
        for port in ba:
            candidates = [e for e in optional if port in e]
            for bridge in candidates:
                first, second = sorted(ba[port])
                a, b = edge(port, first), edge(port, second)
                assert port >= n and adj[port] == {first, second, next(v for v in bridge if v != port)}
                # The avoiding-walk witness is measured in the literal graph.
                assert any({first, second} <= cc for cc in components(adj, {bridge, a, b}))
                assert len(components(adj, {a})) == 1
                assert len(components(adj, {b})) == 1
                assert len(components(adj, {a, b})) == 2
                assert cut_split(n, adj, {bridge}) == cut_split(n, adj, {a, b})
                counts['literal_cycle_port_witnesses'] += 1


def theta_example():
    # K_{2,3} with one leaf on each degree-two middle vertex: not a cactus.
    return 3, frozenset({edge(p, m) for p in (3, 4) for m in (5, 6, 7)} |
                        {edge(i, i + 5) for i in range(3)})


def main():
    counts = Counter()
    for n in range(3, 7):
        for tree in rooted(tuple(range(1, n))):
            for edges in expansions(n, graph(n, tree)):
                check_bridge_shores(n, edges, counts)
                check_ports(n, edges, counts)
                if n <= 4:
                    check_sparsity_and_small_boundaries(n, edges, counts)
                counts['canonical_templates'] += 1
    for q in range(3, 7):
        n, edges = cycle_star(q)
        check_bridge_shores(n, edges, counts)
        check_ports(n, edges, counts)
        counts['canonical_templates'] += 1
    n, edges = theta_example()
    adj = adjacency(edges)
    assert {v for v in adj if len(adj[v]) == 1} == set(range(n))
    assert all(len(adj[v]) >= 3 for v in adj if v >= n)
    check_sparsity_and_small_boundaries(n, edges, counts)
    check_bridge_shores(n, edges, counts)
    counts['non_cactus_examples'] += 1
    print(json.dumps(dict(sorted(counts.items())), indent=2))


if __name__ == '__main__':
    main()
