"""Run from the package root with python checks/verify.py."""
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from edge_support import Network, edge_keys, support
import graphs


def circle(order, hybrid):
    n = len(order)
    edges = [(i, i + n) for i in range(n)]
    edges += [(i, (i + 1) % n) for i in range(n)]
    arcs = (((hybrid - 1) % n, hybrid), ((hybrid + 1) % n, hybrid))
    return Network(tuple(edges), dict(enumerate(order, n)), arcs)


def mark_example():
    # A triangle rooted at its source, with the two descendants on A and B.
    # Suppressing its crown creates two copies of one directed edge to h.
    edge_to_h = (1, 2)
    projection_arcs = [edge_to_h, edge_to_h]
    marked = []
    for copy in range(2):
        arcs = [edge for i, edge in enumerate(projection_arcs) if i != copy]
        arcs.append((3, 2))  # restoration subdivides the directed edge
        undirected = {(1, 3), (3, 4), (1, 5), (2, 6)}
        marked.append((set(arcs), undirected))
    assert marked[0] == marked[1]
    arcs, undirected = marked[0]
    pending = [3, 2]  # crown and hybrid forest entries
    visited = set(pending)
    restored = set(arcs)
    for u in pending:
        for a, b in undirected - {(3, 4)}:
            v = b if a == u else a if b == u else None
            if v is not None and v not in visited:
                visited.add(v)
                pending.append(v)
                restored.add((u, v))
    assert restored == {(1, 2), (3, 2), (3, 1), (1, 5), (2, 6)}
    return {"rooted_classes": 1, "admissible_parallel_copies": len(projection_arcs)}


def caterpillar_metrics(n):
    def canon(a, b):
        return tuple(sorted((a, b), key=repr))

    def prefixes(terminal):
        out = {terminal}
        for i in range(n - 3, 0, -1):
            terminal = canon(i, terminal)
            out.add(terminal)
        return out

    a, b, c = n - 2, n - 1, n
    old = prefixes(canon(a, canon(b, c))) | {canon(b, c)}
    new = prefixes(canon(b, canon(a, c))) | {canon(a, c)}
    assert len(old) == len(new) == n - 1
    assert not (old & new)
    # Explicitly perform the CET on the end of the marked caterpillar.
    # p points toward the unchanged part toward the marker.
    p, u, v = n + 1, n + 2, n + 3
    pair = lambda x, y: frozenset((x, y))
    old_edges = {pair(p, u), pair(u, a), pair(u, v), pair(v, b), pair(v, c)}
    pruned = old_edges - {pair(a, u), pair(p, u), pair(u, v)} | {pair(p, v)}
    transferred = pruned - {pair(v, c)} | {pair(v, u), pair(u, c), pair(u, a)}
    # Interchanging the two singleton arms across uv yields the same graph
    # after exchanging the unlabeled IDs u and v.
    nni = old_edges - {pair(u, a), pair(v, b)} | {pair(u, b), pair(v, a)}
    rename = {u: v, v: u}
    assert transferred == {frozenset(rename.get(x, x) for x in edge) for edge in nni}
    assert nni != old_edges
    return len(old ^ new) // 2


def main():
    graphs.check()
    old = circle("ABCD", 0)
    rotated = circle("CDAB", 2)
    reversed_order = circle("ADCB", 0)
    hybrid_change = circle("ABCD", 1)
    order_change = circle("ABDC", 0)
    assert set(edge_keys(old).values()) == set(edge_keys(rotated).values())
    assert set(edge_keys(old).values()) == set(edge_keys(reversed_order).values())
    networks = [(rotated, 2), (hybrid_change, 1), (order_change, 1)]
    s = support(old, networks)
    assert all(s[e] == (Fraction(1) if e[1] >= 4 else Fraction(1, 2)) for e in s)
    unsigned = support(old, networks, semidirected=False)
    assert all(unsigned[e] == (Fraction(1) if e[1] >= 4 else Fraction(3, 4)) for e in s)
    old_keys = set(edge_keys(old).values())
    total_matches = sum(w * len(old_keys & set(edge_keys(g).values())) for g, w in networks)
    assert sum(s.values()) == Fraction(total_matches, 4)
    # Two distinct cycle blobs joined by a bridge, with nonadjacent key types.
    two = Network(
        ((0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3),
         (1, 6), (2, 7), (4, 8), (5, 9)),
        {6: "A", 7: "B", 8: "C", 9: "D"},
        ((0, 2), (1, 2), (3, 5), (4, 5)),
    )
    assert len(set(edge_keys(two).values())) == len(two.edges)
    crown_examples = {n: caterpillar_metrics(n) for n in range(4, 51)}
    print(json.dumps({
        "caterpillar_families_checked": len(crown_examples),
        "checks_include": ["rotation", "reversal", "hybrid changes", "cycle order changes",
                           "two distinct blobs", "repeated root copies"],
        "parallel_root_examples": mark_example(),
        "signed_cycle_edge_support": "1/2",
        "sum_reference_support": str(sum(s.values())),
        "unsigned_cycle_edge_support": "3/4",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
