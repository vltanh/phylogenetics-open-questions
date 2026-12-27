"""Check the parity and branching rules on decorated cores and semi-directed networks."""

from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from blob_iso import Core, Network, decompose, freeze, graph_type
from checks.verify import compare, relabel
from pair_count import pair_count


def table(n, anchors, edges):
    colours = {i: ((0, 0, 0), frozenset((k, (1, 0, 0)) for k, pair in enumerate(anchors)
                                        if i in pair)) for i in range(n)}
    rows = {i: {} for i in range(n)}
    for u, v in edges:
        rows[u][v] = rows[v][u] = (1, 0, 0)
    return Core((), colours, rows, dict(enumerate(anchors)))


def ribbon(bits):
    n = len(bits)
    return table(2*n, [(2*i, 2*i+1) for i in range(n)],
                 [(2*i+a, 2*((i+1) % n)+(a ^ b)) for i, b in enumerate(bits)
                  for a in (0, 1)])


def branch_net(p, q):
    """Two feed trees enter paired reticulation layers via different matchings."""
    edges = [(0, 1, False)] + [(i // 2, 2+i, False) for i in range(4)]
    for j, a in enumerate((p, q)):
        edges.extend((v+2, 6+2*j+(a[v] // 2), True) for v in range(4))
        edges.extend((6+2*j+b, 10+j, True) for b in (0, 1))
        edges.append((10+j, 12+j, False))
    return {"leaves": {"a": 12, "b": 13}, "edges": edges}


def main():
    for r in (3, 4, 5):
        first = ribbon([0]*r)
        for signs in product((0, 1), repeat=r):
            trace = []
            assert pair_count(first, ribbon(signs), trace=trace) == (0 if sum(signs) % 2 else 2)
            assert trace == [(0, 0, 0)]
    # A subcubic table with uneven exposure forces the initial alignment.
    x = table(5, [(0, 1)], [(0, 2), (0, 3), (1, 4)])
    trace = []
    assert pair_count(x, x, trace=trace) == 2 and trace[0] == (3, 3, 1)
    rng = Random(217)
    matching = [(0, 1, 2, 3), (0, 2, 1, 3), (0, 2, 3, 1)]
    all_data = [branch_net(a, b) for a, b in product(matching, repeat=2)]
    rejected = False
    for data in all_data:
        network = Network(data)
        g, ports = max(decompose(network)[1], key=lambda pair: len(pair[0]))
        core = freeze(g, ports)
        trace = []
        assert pair_count(core, core, trace=trace) > 0
        assert trace[0] == (4, 4, 2)
        assert pair_count(core, core, cutoff=3) is None
        for other in all_data:
            rejected |= compare(network, Network(relabel(other, rng)), plain=bool(graph_type())) == 0
    assert rejected
    print("Parity cycles, forced exposure, branching and matching networks passed.")


if __name__ == "__main__":
    main()
