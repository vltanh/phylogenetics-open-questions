"""Independent small checks of reticulation and guard certificates."""

from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))

from blocks import budget, compress, matrix_profile
from finite_cost import Problem, _networks, minima, phylogenetic
from ordinal_layers import (
    Dag, capped_costs, construct, costs, merge_certificates, native_constraints,
)


def check_capped():
    for widths in ((w,) for w in range(1, 15)):
        for cap in range(2, 10):
            check_profile(widths, cap)
    for widths in ((2, 6, 1, 8), (1, 1, 2), (7, 5, 9)):
        for cap in (2, 3, 4, 7, 12):
            check_profile(widths, cap)


def check_profile(widths, cap):
    bound = capped_costs(widths, cap)
    qt = [(w + cap - 3) // (cap - 1) for w in widths]
    assert all(max(0, (q-1)*(cap-1)) < w-1 <= q*(cap-1) if w > 1 else q == 0
               for w, q in zip(widths, qt))
    assert bound.normal_extra_leaves == sum((w-2) // (cap-1) for w in widths if w > 1)
    assert bound.excess == costs(widths).binary_reticulations
    if cap == 2:
        assert bound.normal_extra_leaves == costs(widths).normal_extra_leaves
    for g in (bound.normal_extra_leaves, bound.normal_extra_leaves + 2):
        dag = Dag(construct(widths, 'capped-normal', g, cap))
        assert dag.tree_child() and dag.shortcut_free() and phylogenetic(dag)
        assert max(map(len, dag.parents.values())) <= cap
        assert dag.reticulation_vertices() == bound.reticulations
        assert dag.excess() == bound.excess
        leaves = {a for a, children in dag.graph.items() if not children}
        assert len(leaves) == 1 + sum(widths) + g
        cert = merge_certificates(dag, widths)
        assert sum(c['excess'] for c in cert) == bound.excess
        assert len({x for c in cert for x in c['guard_witnesses'].values()}) == (
            bound.normal_extra_leaves)
        required, forbidden = native_constraints(widths)
        for mode in ('strict', 'weak', 'defined'):
            assert Problem(leaves, required, forbidden, mode).accepts(dag)


def check_support():
    a, b, c = (0, 0), (0, 1), (1, 1)
    # The diamond with incomparable parents above both tips has no unique LCA of b.
    diamond = Dag({-3: [-2, -1], -2: [0, 1], -1: [0, 1], 0: [], 1: []})
    assert len(minima(diamond, b)) == 2 and diamond.excess() == 2
    for mode, minimum in [('weak', 2), ('defined', 0), ('strict', 0)]:
        Q = Problem([0, 1], [], [(b, b)], mode)
        k, witness = Q.optimum()
        assert k == minimum == witness.excess()
        assert phylogenetic(witness) and Q.accepts(witness)
        assert Q.accepts(diamond) == (mode != 'defined')
        Q = Problem([0, 1], [], [(a, b)], mode)
        assert not Q.within(1)
        assert bool(Q.within(2)) == (mode != 'defined')
        assert Q.accepts(diamond) == (mode != 'defined')
        if Q.accepts(diamond):
            assert len(minima(Q.compact(diamond), b)) == 2
        R = Problem([0, 1], [(b, b)], [], mode)
        assert not R.accepts(diamond)
        assert R.optimum()[0] == 0
        assert not Problem([0, 1], [(b, a)], [], mode).within(2)
        assert not Problem([0, 1], [(a, c), (c, a)], [], mode).within(2)
    singleton = Problem([0], [(a, a)], [], 'defined')
    assert singleton.optimum()[0] == 0
    path = Dag({-2: [-1], -1: [0], 0: []})
    assert singleton.compact(path).graph == {0: []}
    # A required directed cycle forces equality, including a reversed endpoint encoding.
    star = Dag({-1: [0, 1, 2], 0: [], 1: [], 2: []})
    cycle = [(b, (0, 2)), ((0, 2), (1, 2)), ((1, 2), (1, 0))]
    assert Problem(range(3), cycle, []).accepts(star)
    assert not Problem(range(3), cycle[:-1], []).accepts(star)
    required, forbidden = native_constraints([2])
    assert Problem(range(3), required, forbidden).optimum()[0] == 1


def brute(count, budget):
    """Examine every edge subset in a fixed order with two tips."""
    labels = tuple(range(-count, 2))
    candidates = [(v, w) for v, w in combinations(labels, 2) if v < 0]
    for flags in product((False, True), repeat=len(candidates)):
        graph = {v: [] for v in labels}
        incoming = dict.fromkeys(labels, 0)
        for (u, v), active in zip(candidates, flags):
            if active:
                graph[u].append(v)
                incoming[v] += 1
        if any(incoming[v] == 0 for v in labels[1:]):
            continue
        if sum(flags) - len(labels) + 1 > budget:
            continue
        if any(len(graph[v]) < (1 if incoming[v] >= 2 else 2) for v in labels if v < 0):
            continue
        yield tuple(tuple(graph[v]) for v in labels)


def check_search():
    for budget in range(3):
        fast = set()
        for dag in _networks((0, 1), budget):
            count = len(dag.graph) - 2
            assert len(dag.graph) <= 2 * (2 + dag.excess()) - 1
            assert phylogenetic(dag) and dag.excess() <= budget
            if count <= 4:
                fast.add(tuple(tuple(dag.graph[v]) for v in sorted(dag.graph)))
        assert fast == {g for count in range(1, 5) for g in brute(count, budget)}


def check_compaction():
    # Overlapping witnesses for selected pairs need not retain all common ancestors.
    graphs = list(_networks((0, 1, 2), 1))
    graphs.append(Dag({-4: [-3, -2, -1], -3: [0, 1], -2: [0, 1],
                       -1: [0, 1, 2], 0: [], 1: [], 2: []}))
    tests = ([(0, 0), (0, 1), (0, 2), (1, 2)], [(1, 2)], [])
    for dag in graphs:
        for pairs in tests:
            Q = Problem(range(3), [], [(p, p) for p in pairs])
            assert Q.accepts(dag)
            small = Q.compact(dag)
            assert Q.accepts(small) and phylogenetic(small)
            assert len(small.graph) <= Q.limit and small.excess() <= Q.limit ** 2
            assert all(small.down[v] == (dag.down[v] & set(small.graph)) for v in small.graph)
            for p in pairs:
                m, msmall = minima(dag, p), minima(small, p)
                assert (len(m) == 1) == (len(msmall) == 1)
                if len(m) == 1:
                    assert m == msmall


def check_packing():
    # Disjoint reticulations with different focal leaves and no order between layers.
    dag = Dag({
        -1: [-2, -3], -2: [-4, -5], -3: [-6, -7], -4: [1, -8], -5: [2, -8],
        -6: [4, -9], -7: [5, -9], -8: [0], -9: [3], **{v: [] for v in range(6)}})
    p = [(0, 1), (0, 2), (3, 4), (3, 5)]
    forbidden = [((1, 1), p[1]), ((2, 2), p[0]), ((4, 4), p[3]), ((5, 5), p[2]),
                 ((0, 0), p[2]), ((0, 0), p[3])]
    for mode in ('strict', 'weak', 'defined'):
        assert Problem(range(6), [(q, q) for q in p], forbidden, mode).accepts(dag)
    used = set()
    for target, pair in [(0, p[:2]), (3, p[2:])]:
        starts = [dag.lca(q) for q in pair]
        assert all(a not in dag.down[b] for a, b in [starts, starts[::-1]])
        assert all(target in dag.down[a] for a in starts)
        interior = {v for v in dag.graph if v not in starts and target in dag.down[v]
                    and any(v in dag.down[a] for a in starts)}
        assert not used & interior
        assert sum(len(dag.parents[v]) - 1 for v in interior) == 1
        used |= interior
    assert dag.excess() == dag.reticulation_vertices() == 2


def check_routing(dag, width):
    result = compress(dag, width)
    old = set(dag.graph)
    assert result.root == dag.root and phylogenetic(result)
    assert sum(map(len, result.graph.values())) <= budget(len(old), width)
    assert all(dag.down[v] == result.down[v] & old for v in old)
    # A matching incomparable vertex rules out uniqueness at any added vertex.
    for v in set(result.graph) - old:
        assert len(result.parents[v]) >= 2 and result.graph[v]
        assert any(v not in result.down[w] and w not in result.down[v]
                   and result.down[w] & old == result.down[v] & old
                   for w in set(result.graph) - old)
    for a, b in combinations(sorted(old), 2):
        before, after = minima(dag, (a, b)), minima(result, (a, b))
        assert (len(before) == 1) == (len(after) == 1)
        if len(before) == 1:
            assert before == after
    return result


def check_tables():
    diamond = Dag({-3: [-2, -1], -2: [0, 1], -1: [0, 1], 0: [], 1: []})
    result = check_routing(diamond, 3)
    assert len(result.graph) > len(diamond.graph) and len(minima(result, (0, 1))) == 2
    # Nested incomparable predecessor sets and targets with a least predecessor.
    nested = Dag({-6: [-5, -4, -3], -5: [-2, -1], -4: [-2, -1], -3: [-1, 3],
                  -2: [0, 1], -1: [1, 2], 0: [], 1: [], 2: [], 3: []})
    result = check_routing(nested, 4)
    added = set(result.graph) - set(nested.graph)
    assert any(set(result.graph[v]) & added for v in added)
    for width in range(1, len(nested.graph)+2):
        check_routing(nested, width)
    for dag in _networks((0, 1, 2), 1):
        # Test all old LCAs including ambiguous ones, retaining only compact internal nodes.
        pairs = combinations(range(3), 2)
        Q = Problem(range(3), [], [(p, p) for p in pairs])
        small = Q.compact(dag)
        for s in (1, 3, 5):
            assert Q.accepts(check_routing(small, s))
    for mode in ('strict', 'weak', 'defined'):
        family = []
        for bits in product((False, True), repeat=4):
            Q, dag = matrix_profile([bits[:2], bits[2:]], mode)
            assert phylogenetic(dag) and Q.accepts(dag)
            assert len(Q.support) == 4 and Q.limit == 14
            small = Q.compact(dag)
            for s in (1, 2, 5):
                compressed = check_routing(small, s)
                assert Q.accepts(compressed) and compressed.excess() <= budget(Q.limit, s)
            family.append((Q, dag))
        for i, (Q, _) in enumerate(family):
            assert all(Q.accepts(dag) == (i == j) for j, (_, dag) in enumerate(family))
    for s in range(6, 17):
        r = 4**s
        k = r*r // (96*s)
        t = 2*r+1+k
        assert (2*t+1).bit_length() * (1+2*r+1+6*t) < r*r
        for m in (r, 6*r+2):
            assert s * budget(m, s) <= 24*m*m


def run():
    check_capped()
    check_support()
    check_search()
    check_compaction()
    check_packing()
    check_tables()


if __name__ == '__main__':
    run()
    print('General cost, packing and compactness checks passed.')
