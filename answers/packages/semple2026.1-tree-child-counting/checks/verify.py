"""Check the reduction by explicit switching and independent-set enumeration."""

from fractions import Fraction
from itertools import combinations, product
from math import comb

from reduction import construct, decode_coefficients, display_cluster_family


def graph_family(m):
    possible = tuple(combinations(range(m), 2))
    for mask in range(1 << len(possible)):
        yield tuple(edge for i, edge in enumerate(possible) if mask & (1 << i))


def independent_coefficients(m, edges):
    result = [0] * (m + 1)
    for mask in range(1 << m):
        if all(not ((mask >> v) & (mask >> w) & 1) for v, w in edges):
            result[mask.bit_count()] += 1
    return result


def scaled_value(m, q, k, coefficients):
    return 2**(m + q) * sum(
        count * Fraction(-1, 2**k)**degree for degree, count in enumerate(coefficients)
    )


def check_graph(net):
    parent, child = [set() for _ in range(net.order)], [set() for _ in range(net.order)]
    for a, b in net.arcs:
        parent[b].add(a)
        child[a].add(b)
    assert len(net.arcs) == len(set(net.arcs))
    assert len(set(net.labels.values())) == len(net.labels)
    for node in range(net.order):
        expected = {(0, 2)} if node == net.root else (
            {(1, 0)} if node in net.labels else {(1, 2), (2, 1)}
        )
        assert (len(parent[node]), len(child[node])) in expected
        assert not child[node] or any(len(parent[c]) == 1 for c in child[node])
        for adj in parent[node] | child[node]:
            assert not ((parent[node] | child[node]) & (parent[adj] | child[adj]))

    # Strict DAG check, plus enumerate every arc with a second directed path.
    def descendants(starts):
        seen, stack = set(), list(starts)
        while stack:
            node = stack.pop()
            if node not in seen:
                seen.add(node)
                stack.extend(child[node])
        return seen

    assert all(v not in descendants(child[v]) for v in range(net.order))
    assert descendants({net.root}) == set(range(net.order))
    shortcuts = {(u, v) for u, v in net.arcs if v in descendants(child[u] - {v})}
    assert shortcuts == {(a, retic) for retic, (a, _) in net.local_parents}


def close_pair(family, a, b, c):
    return any(cluster & (a | b | c) == a | b for cluster in family)


def check_switching_fibers(net, m, check_triples=False):
    all_outputs = set()
    visited = 0
    q = len(net.connector_parents)
    for connector_choices in product(range(2), repeat=q):
        occupied = {net.connector_branches[i][j] for i, j in enumerate(connector_choices)}
        fiber = set()
        for local in product(range(2), repeat=m):
            hierarchy = display_cluster_family(net, local, connector_choices)
            fiber.add(hierarchy)
            visited += 1
            if check_triples:
                for ((left, right), tip), which in zip(
                    zip(net.connector_branches, net.connector_tips, strict=True),
                    connector_choices, strict=True
                ):
                    a, b, c = (1 << net.labels[vertex] for vertex in
                               (net.anchors[left], net.anchors[right], tip))
                    assert close_pair(hierarchy, a, c, b) == (which == 0)
                    assert close_pair(hierarchy, b, c, a) == (which == 1)
        assert len(fiber) == 1 << len(occupied & set(range(m)))
        assert not fiber & all_outputs
        all_outputs.update(fiber)
    return len(all_outputs), visited


def main():
    cases, switchings, full_decodes = 0, 0, 0
    for m in range(1, 5):
        for edges in graph_family(m):
            degree = max(sum(v in edge for edge in edges) for v in range(m))
            k = max(2, degree + 1)
            net = construct(m, edges, k)
            check_graph(net)
            d, evaluated = check_switching_fibers(net, m, check_triples=(m <= 3))
            coeffs = independent_coefficients(m, edges)
            assert d == scaled_value(m, len(net.connector_parents), k, coeffs)
            cases += 1
            switchings += evaluated
            if m <= 2:
                padded = construct(m, edges)
                check_graph(padded)
                count, extra = check_switching_fibers(padded, m, check_triples=True)
                assert decode_coefficients(m, len(padded.connector_parents), count) == coeffs
                switchings += extra
                full_decodes += 1

    # I(P_m) has coefficient choose(m-j+1,j). Test large signed-digit arithmetic.
    m = 30
    path = construct(m, [(i, i + 1) for i in range(m - 1)])
    check_graph(path)
    expected = [comb(m - j + 1, j) if j <= m - j + 1 else 0 for j in range(m + 1)]
    q = len(path.connector_parents)
    value = scaled_value(m, q, m + 2, expected)
    assert value.denominator == 1
    assert decode_coefficients(m, q, value.numerator) == expected
    print(f"{cases} small labelled graphs, {switchings} explicit switchings, "
          f"{full_decodes} padded oracle decodes, and all {m + 1} coefficients of P_{m}")


if __name__ == "__main__":
    main()
