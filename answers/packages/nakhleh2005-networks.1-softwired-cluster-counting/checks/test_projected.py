"""Switching, projection and canonical hierarchy checks."""
from itertools import product
from enumerate_outputs import enumerate_outputs, keys
from projected import construct, check_structure, projections, row_count, ports
from verify import network_from_multigraph, simple_graphs, formula_count


def test_dictionary():
    for n in range(1, 5):
        for edges in simple_graphs(n):
            net = network_from_multigraph(n, edges)
            trees, clusters = enumerate_outputs(net.children, net.leaves)
            assert len(trees) == 2 ** (n + len(edges))
            assert len(clusters) == formula_count(n, edges)
    triangle = {"r": ["a", "v"], "a": ["h", "b"], "b": ["h", "B"],
                "h": ["A"], "A": [], "B": [], "v": []}
    tips = {"A": "a", "B": "b", "v": "c"}
    repeated = list(keys(triangle, tips))
    assert len(repeated) == 2 and repeated[0] == repeated[1]
    assert len(enumerate_outputs(triangle, tips)[0]) == 1
    assert enumerate_outputs({"r": []}, {"r": "only"}) == ({frozenset({1})}, set())


def test_panel():
    for x in (1, 2, 3):
        visible = [[], [1], list(range(1, x+1))]
        formulas = [[], [(1,1,1), (-1,-1,-1)], [(1,-1,x)], [(-x,1,x)]]
        if x == 3:
            formulas.extend([[(1,-2,3), (2,2,-3)], [(-1,2,3), (1,-2,-3)]])
        for obs, cnf in product(visible, formulas):
            net, t, q = construct(x, obs, cnf)
            check_structure(net)
            assert len(net.leaves) == 2*q
            m = len(ports(x, cnf))
            count = row_count(x, obs, cnf, t)
            assert (count >> (t*m)) == len(projections(x, obs, cnf))
    for triple in product((-2,-1,1,2), repeat=3):
        cnf = [triple, (-1,-1,-1)]
        n = len(ports(2, cnf))
        assert row_count(2, [2], cnf, 6) >> (6*n) == len(projections(2, [2], cnf))


def test_actual_outputs():
    # The ordinary core is small enough to enumerate directly with a marker.
    for obs in ([], [1]):
        net, t, q = construct(1, obs, [], markers=1)
        check_structure(net)
        labels = sorted(net.leaves.values())
        mask = lambda x: 1 << labels.index(x)
        sides = {mask("anchor0"), mask("anchor1")}
        tag = mask("marker0")
        clusters = set()
        for key in keys(net.children, net.leaves):
            clusters.update(key)
        clusters.discard((1 << len(labels))-1)
        side_clusters = {c for c in clusters if any(c & b for b in sides)}
        assert all((c ^ tag) in side_clusters for c in side_clusters)
        assert all(not c & tag or c == tag for c in clusters - side_clusters)
        words = row_count(1, obs, [], t)
        assert len(side_clusters) == 2 * (1 << q) * words
        # Each additional marker doubles the side patterns and adds a singleton.
        full, _, width = construct(1, obs, [])
        check_structure(full)
        count = (len(side_clusters) << (width-q)) + len(clusters-side_clusters) + width-q
        assert count >> (1+width+t*2) == len(projections(1, obs, []))


if __name__ == "__main__":
    test_dictionary()
    test_panel()
    test_actual_outputs()
    print("Tree keys, proper clusters, temporal networks and projected assignments agree.")
