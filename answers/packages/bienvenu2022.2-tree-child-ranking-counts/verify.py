"""Independent exact checks for the incidence reduction and prime gadget."""
from itertools import combinations
from rankings import (binary_realization, blowup, event_graph, incidence_network, recover_incidence,
                      ranking_count, subset_count, topological)


def check_network(network, binary):
    children = {u: set() for u in network}
    for v, pred in network.items():
        for u in pred:
            children[u].add(v)
    order = topological(network)
    assert order is not None and sum(not p for p in network.values()) == 1
    reach = {}
    for v in reversed(order):
        if not children[v]:
            assert len(network[v]) == 1
        elif len(network[v]) == 2:
            assert len(children[v]) == 1
            assert not children[next(iter(children[v]))]
        else:
            assert len(network[v]) <= 1
            assert len(children[v]) == 2 if binary else len(children[v]) >= 2
        if children[v]:
            assert any(len(network[u]) == 1 for u in children[v])
        reach[v] = set(children[v])
        for u in children[v]:
            assert not (children[v] & reach[u])  # no shortcut
            reach[v].update(reach[u])


def incidence(n, edges):
    parents = {('root',): set()}
    for u in range(n):
        parents['v', u] = {('root',)}
    for i, edge in enumerate(edges):
        parents['e', i] = {('v', u) for u in edge}
    return parents


def graphs():
    total = 0
    for n in range(5):
        all_edges = list(combinations(range(n), 2))
        for mask in range(1 << len(all_edges)):
            edges = [e for j, e in enumerate(all_edges) if (mask >> j) & 1]
            poset = incidence(n, edges)
            network = incidence_network(n, edges)
            check_network(network, False)
            assert ranking_count(network) == subset_count(poset)
            total += 1
    return total


def prime_queries():
    total = 0
    sample = [(1, []), (2, []), (2, [(0, 1)]), (3, [(0, 1)]), (3, [(0, 1), (1, 2)])]
    for n, edges in sample:
        original = incidence(n, edges)
        target = subset_count(original)
        value, modulus = 0, 1
        for p in (3, 5, 7):
            if p < max(n, len(edges)):
                continue
            expanded = blowup(original, p)
            network = binary_realization(expanded)
            check_network(network, True)
            actual = subset_count(event_graph(network))
            assert actual == subset_count(expanded)
            residue = actual % p
            assert residue == target % p
            value += modulus * ((residue-value) * pow(modulus, -1, p) % p)
            modulus *= p
            total += 1
        assert modulus > target and value == target
    return total


if __name__ == '__main__':
    print('Semi-binary reductions on', graphs(), 'simple input graphs through four vertices.')
    print('Binary oracle and CRT checks on', prime_queries(), 'prime expansions.')
    examples = [(0, []), (1, []), (2, []), (2, [(0, 1)]), (3, [(0, 1), (1, 2)])]
    for n, edges in examples:
        assert recover_incidence(n, edges) == subset_count(incidence(n, edges))
    print('Full prime-interval recovery using the literal binary network ranking oracle passed on five graphs.')
