#!/usr/bin/env python3
"""Construct distinct unweighted triplets and an actual canonical level-one DAG.

Library entry point: construct({"n": n, "arcs": [[u,v], ...], "order": [...]})
The optional order must permute 0..n-1; its default is increasing vertex order.
Parallel source arcs are allowed. Isolated vertices are removed. The zero-arc
instance produces an empty triplet set and network=null (the trivial case).

The optional --check uses the separate DAG switching/LCA checker; it does not
use the port predicate or the construction's predicted score. This check lists
all displayed triples and is intended for small examples, not large instances.
Only Python's standard library is required.
"""
import argparse
import json
from pathlib import Path
import sys


def construct(data):
    """Return a JSON-serializable triplet set, canonical DAG, and score formula."""
    if not isinstance(data, dict):
        raise ValueError("input must be a JSON object")
    n, edges = data.get("n"), data.get("arcs")
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    if not isinstance(edges, list):
        raise ValueError("arcs must be a list of [tail, head] pairs")
    for e, edge in enumerate(edges):
        if not isinstance(edge, (list, tuple)) or len(edge) != 2:
            raise ValueError(f"arc {e} must have exactly two endpoints")
        u, v = edge
        if any(type(x) is not int or not 0 <= x < n for x in edge):
            raise ValueError(f"arc {e} endpoints must be integers in 0..n-1")
        if u == v:
            raise ValueError(f"arc {e} is a loop; the reduction requires loopless input")
    order = data.get("order", list(range(n)))
    if (not isinstance(order, list) or any(type(v) is not int for v in order)
            or sorted(order) != list(range(n))):
        raise ValueError("order must be a permutation of 0..n-1")

    active = {v for edge in edges for v in edge}
    used_order = [v for v in order if v in active]
    rank = {v: i for i, v in enumerate(used_order)}
    m = len(edges)
    forward = sum(rank[u] < rank[v] for u, v in edges)
    result = {
        "format": "distinct-unweighted-triplet-reduction-v1",
        "source": {"n": n, "arcs": edges, "order": order,
                   "retained_order": used_order,
                   "removed_isolated_vertices": sorted(set(range(n)) - active)},
        "summary": {"source_arcs": m, "source_order_score": forward,
                    "triplet_count": 9 * m, "taxon_count": len(active) + 2 * m + 2 if m else 0,
                    "canonical_score_formula": "8 * source_arcs + source_order_score",
                    "predicted_canonical_score": 8 * m + forward},
        "taxa": [], "triplets": [], "network": None,
    }
    if not m:
        return result

    def triplet(x, y, z):
        return (*sorted((x, y)), z)

    observations = set()
    for e, (u0, v0) in enumerate(edges):
        u, v, b, z = f"v{u0}", f"v{v0}", f"b{e}", f"z{e}"
        block = [("a", b, z), ("a", z, "c"), (b, z, "a"), ("c", z, b),
                 (u, b, "a"), (b, z, u), (v, b, "a"), (b, z, v), (z, v, u)]
        observations.update(triplet(*t) for t in block)
    if len(observations) != 9 * m:
        raise AssertionError("the construction did not produce 9m distinct observations")
    taxa = ["a", "c", *(f"v{v}" for v in sorted(active)),
            *(label for e in range(m) for label in (f"b{e}", f"z{e}"))]
    result["taxa"] = taxa
    result["triplets"] = [{"cherry": [x, y], "outgroup": z}
                          for x, y, z in sorted(observations)]

    # Direct graph construction, without address predicates or recursive trees.
    arcs, leaves, next_node = [], {}, 0

    def node(label=None):
        nonlocal next_node
        v = next_node
        next_node += 1
        if label is not None:
            leaves[str(v)] = label
        return v

    root, reticulation = node(), node()
    for side in (["a", *(f"v{v}" for v in used_order), *(f"b{e}" for e in range(m))],
                 ["c"]):
        parent = root
        for label in side:
            branch = node()
            arcs.extend(([parent, branch], [branch, node(label)]))
            parent = branch
        arcs.append([parent, reticulation])

    # A binary caterpillar on the private z taxa sits below the reticulation.
    parent = reticulation
    for e in range(m - 1):
        branch = node()
        arcs.extend(([parent, branch], [branch, node(f"z{e}")]))
        parent = branch
    arcs.append([parent, node(f"z{m - 1}")])
    result["network"] = {"root": root, "node_count": next_node,
                         "arcs": arcs, "leaf_labels": leaves}
    return result


def check_small(result):
    """Check the emitted DAG and score by independent switchings/LCA code."""
    if __package__:
        from .graph_display import displayed, topology
    else:
        from graph_display import displayed, topology

    if result["network"] is None:
        assert not result["triplets"] and not result["taxa"]
        return {"status": "passed", "method": "empty instance", "displayed_input_triplets": 0}
    graph = result["network"]
    arcs = {v: set() for v in range(graph["node_count"])}
    for u, v in graph["arcs"]:
        arcs[u].add(v)
    leaves = {label: int(v) for v, label in graph["leaf_labels"].items()}
    parents, _ = topology(arcs)
    assert set(leaves) == set(result["taxa"])
    reticulations = 0
    for v, children in arcs.items():
        degrees = len(parents[v]), len(children)
        if v == graph["root"]:
            assert degrees == (0, 2)
        elif v in leaves.values():
            assert degrees == (1, 0)
        elif degrees == (2, 1):
            reticulations += 1
        else:
            assert degrees == (1, 2)
    assert reticulations == 1
    queries = {(*sorted(t["cherry"]), t["outgroup"]) for t in result["triplets"]}
    assert len(queries) == result["summary"]["triplet_count"]
    assert all(len({x, y, z}) == 3 for x, y, z in queries)
    assert {x for t in queries for x in t} == set(result["taxa"])
    actual = len(displayed(arcs, leaves) & queries)
    assert actual == result["summary"]["predicted_canonical_score"]
    return {"status": "passed", "method": "actual DAG switchings and rooted-tree LCA depths",
            "displayed_input_triplets": actual, "reticulations": reticulations,
            "scope": "literal network emitted by this command"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON input path, or - for stdin")
    parser.add_argument("-o", "--output", help="write JSON here instead of stdout")
    parser.add_argument("--check", action="store_true", help="independently check a small emitted DAG")
    args = parser.parse_args()
    try:
        raw = sys.stdin.read() if args.input == "-" else Path(args.input).read_text()
        result = construct(json.loads(raw))
        if args.check:
            result["verification"] = check_small(result)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    output = json.dumps(result, indent=2) + "\n"
    if args.output:
        Path(args.output).write_text(output)
    else:
        sys.stdout.write(output)


if __name__ == "__main__":
    main()
