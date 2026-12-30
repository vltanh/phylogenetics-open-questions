"""Independent orientation census, product checks and direct certificate replay."""

from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"code"))
from regular_orientation import (Graph, cartesian, degree_factor, lift, regular_instance,
                                  restrict, verify_nt_st)


def direct_orientations(graph, stats):
    """All acyclic non-transitive orientations using bitset transitive closure."""
    count = graph.order
    out = [0] * count
    valid = []
    for mask in range(1 << len(graph.edges)):
        stats["raw_orientation_masks"] += 1
        out[:] = [0] * count
        incoming = 0
        arcs = []
        for i,(u,v) in enumerate(graph.edges):
            if (mask >> i) & 1:
                u,v = v,u
            out[u] |= 1 << v
            incoming |= 1 << v
            arcs.append((u,v))
        if incoming.bit_count() != count-1:
            continue
        reachable = out.copy()
        for k in range(count):
            for u in range(count):
                if (reachable[u] >> k) & 1:
                    reachable[u] |= reachable[k]
        if any((reachable[u] >> u) & 1 for u in range(count)):
            continue
        if any((reachable[v] & out[u]) != 0 for u,v in arcs):
            continue
        source = next(u for u in range(count) if not (incoming >> u) & 1)
        sink = tuple(u for u in range(count) if out[u]==0)
        valid.append((source,sink,frozenset(arcs)))
    return set(valid)


def all_graphs(order):
    possible = tuple(combinations(range(order),2))
    for mask in range(1 << len(possible)):
        yield Graph(order,tuple(edge for i,edge in enumerate(possible) if (mask >> i)&1))


def check_product(left,right,stats):
    left_ways = direct_orientations(left,stats)
    right_ways = direct_orientations(right,stats)
    actual = direct_orientations(cartesian(left,right),stats)
    width = right.order
    expected = {
        (s*width+x, tuple(sorted(u*width+v for u in t for v in y)),
         lift(left,right,arcs,directions))
        for s,t,arcs in left_ways for x,y,directions in right_ways
    }
    assert actual == expected
    for source,sinks,arcs in actual:
        a,b = restrict(left,right,arcs)
        assert any(a == arcs for _, _, arcs in left_ways)
        assert any(b == arcs for _, _, arcs in right_ways)
        if len(sinks)==1:
            assert verify_nt_st(cartesian(left,right),arcs,source,sinks[0])
        assert lift(left,right,a,b) == arcs
        stats["individual_lift_restriction_checks"] += 1
    stats["exact_product_censuses"] += 1


def check_regular_lift(stats):
    cube = Graph(8,tuple((u,u|(1<<i)) for u in range(8) for i in range(3)
                         if not u & (1<<i)))
    assert verify_nt_st(cube,frozenset(cube.edges),0,7)
    for k in range(4,17):
        factor,arcs,low,high = degree_factor(k-3)
        assert set(factor.degrees()) == {k-3}
        assert verify_nt_st(factor,arcs,low,high)
        graph,s,t = regular_instance(cube,0,7,k)
        assert set(graph.degrees()) == {k}
        lifted = lift(cube,factor,cube.edges,arcs)
        assert verify_nt_st(graph,lifted,s,t)
        assert restrict(cube,factor,lifted) == (frozenset(cube.edges),arcs)
        stats["regular_degree_certificates"] += 1


def check_crown_uniqueness(stats):
    for degree in range(2, 5):
        factor, known, source, sink = degree_factor(degree)
        fixed = frozenset((a, b) for a, b in known if a == source or b == sink)
        middle = tuple(edge for edge in factor.edges
                       if source not in edge and sink not in edge)
        admissible = set()
        for directions in product((False, True), repeat=len(middle)):
            arcs = fixed | frozenset(
                edge[::-1] if reverse else edge
                for edge, reverse in zip(middle, directions, strict=True)
            )
            if verify_nt_st(factor, arcs, source, sink):
                admissible.add(arcs)
        assert admissible == {known}
        stats["crown_fixed_terminal_uniqueness_checks"] += 1


if __name__ == "__main__":
    stats = Counter()
    edge = Graph(2,((0,1),))
    path = Graph(3,((0,1),(1,2)))
    square = Graph(4,((0,1),(0,2),(1,3),(2,3)))
    for n in range(1,5):
        for graph in all_graphs(n):
            check_product(graph,edge,stats)
    cycle = Graph(5, ((0, 1), (0, 4), (1, 2), (2, 3), (3, 4)))
    for left, right in ((path, path), (square, path), (cycle, edge)):
        check_product(left, right, stats)
    check_regular_lift(stats)
    check_crown_uniqueness(stats)
    print(json.dumps(dict(stats),indent=2,sort_keys=True))
