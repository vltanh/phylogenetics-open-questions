"""DLT over soft binary refinements of a gene tree and a fixed species graph."""

from importlib.util import module_from_spec, spec_from_file_location
from math import inf
from pathlib import Path

module_path = Path(__file__).resolve().parents[1] / "gorecki2004.4-leaf-occurrences" / "occurrences.py"
spec = spec_from_file_location("dlt_occurrences", module_path)
dlt = module_from_spec(spec)
spec.loader.exec_module(dlt)


def splits(mask):
    """All unordered bipartitions of the set bits; the lowest bit is on the left."""
    right = (mask - 1) & mask
    anchor = mask & -mask
    while right:
        if right & anchor == 0:
            yield mask ^ right, right
        right = (right - 1) & mask


def refinements(mask):
    """Rooted binary trees on marked child positions, with each topology emitted once."""
    if mask.bit_count() == 1:
        yield mask.bit_length() - 1
    else:
        for a, b in splits(mask):
            for left in refinements(a):
                for right in refinements(b):
                    yield left, right


def binary_hosts(graph):
    nodes = [s for s, entry in graph.items() if not isinstance(entry, str)
             and entry[0] == "speciation" and len(entry) > 3]

    def extend(i, working):
        if i == len(nodes):
            yield working
            return
        root = nodes[i]
        children = graph[root][1:]
        for shape in refinements((1 << len(children)) - 1):
            new = dict(working)

            def install(v, node=None):
                if isinstance(v, int):
                    return children[v]
                if node is None:
                    node = object()
                new[node] = ("speciation", install(v[0]), install(v[1]))
                return node

            install(shape, root)
            yield from extend(i + 1, new)

    yield from extend(0, graph)


def soft_score(gene, graph, root, costs=(1, 1, 1), *, loss_rule="2018"):
    """Minimize over refinements. Input is normalized and already family-restricted."""
    best = inf
    for host in binary_hosts(graph):
        order = dlt.postorder(host, root, costs, loss_rule)

        def table(g):
            if isinstance(g, str):
                return dlt.conditional(host, order, costs, loss_rule, label=g)
            if len(g) < 2:
                raise ValueError("a gene branching must have at least two children")
            by_set = {1 << i: table(child) for i, child in enumerate(g)}
            full = (1 << len(g)) - 1
            for mask in range(1, full + 1):
                if mask in by_set:
                    continue
                candidates = (dlt.conditional(host, order, costs, loss_rule, children=(by_set[a], by_set[b]))
                              for a, b in splits(mask))
                exact, below = next(candidates)
                for other_exact, other_below in candidates:
                    for s in order:
                        exact[s] = min(exact[s], other_exact[s])
                        below[s] = min(below[s], other_below[s])
                by_set[mask] = exact, below
            return by_set[full]

        best = min(best, min(table(gene)[0].values()))
    return best
