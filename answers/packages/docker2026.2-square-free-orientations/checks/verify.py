"""Independent exhaustive fork check and graph-reduction replay."""

from collections import Counter, deque
from itertools import combinations, product

from construct import (FORK_ARCS, FORK_EDGES, FORK_VERTICES, PORTS, STRETCHED,
                       WIRE_ARCS, WIRE_ENTRY, WIRE_EXIT, WIRE_VERTICES, build)


def adjacency(vertices, arcs):
    outgoing = {u: [] for u in vertices}
    incoming = {u: [] for u in vertices}
    for u, v in arcs:
        outgoing[u].append(v)
        incoming[v].append(u)
    return outgoing, incoming


def dag(outgoing, incoming):
    pending = {v: len(edges) for v, edges in incoming.items()}
    ready = deque(v for v, n in pending.items() if n == 0)
    count = 0
    while ready:
        u = ready.popleft()
        count += 1
        for v in outgoing[u]:
            pending[v] -= 1
            if pending[v] == 0:
                ready.append(v)
    return count == len(outgoing)


def reachable(outgoing, start, target, skip=None):
    pending = [start]
    visited = {start}
    for u in pending:
        for v in outgoing[u]:
            if (u, v) == skip or v in visited:
                continue
            if v == target:
                return True
            visited.add(v)
            pending.append(v)
    return False


def orientation(vertices, arcs, sources, sinks, exempt=()):
    outgoing, incoming = adjacency(vertices, arcs)
    assert {v for v in vertices if not incoming[v]} == set(sources)
    assert {v for v in vertices if not outgoing[v]} == set(sinks)
    assert dag(outgoing, incoming)
    assert all(frozenset((u, v)) in exempt or not reachable(outgoing, u, v, (u, v))
               for u, v in arcs)


def no_short_cycles(vertices, edges, lower):
    outgoing, _ = adjacency(vertices, edges + [(v, u) for u, v in edges])
    assert all(u != v for u, v in edges)
    assert len({frozenset(edge) for edge in edges}) == len(edges)
    for start in vertices:
        def check(prefix):
            for u in outgoing[prefix[-1]]:
                if u == prefix[0] and len(prefix) >= 3:
                    raise AssertionError(f"Short cycle: {prefix}")
                if u not in prefix and len(prefix) + 1 < lower:
                    check(prefix + (u,))
        check((start,))


def fork_check():
    orientation(FORK_VERTICES, FORK_ARCS, PORTS[:1], PORTS[1:])
    no_short_cycles(FORK_VERTICES,
                    [e for e in FORK_EDGES if frozenset(e) not in STRETCHED], 6)
    vertices = range(len(FORK_VERTICES))
    positions = {v: i for i, v in enumerate(FORK_VERTICES)}
    edges = [(positions[u], positions[v]) for u, v in FORK_EDGES]
    ports = tuple(map(positions.get, PORTS))
    exempt = {frozenset((positions[u], positions[v])) for u, v in FORK_EDGES
              if frozenset((u, v)) in STRETCHED}
    counts = Counter()
    accepted_example = set()
    for bits in product((False, True), repeat=len(edges)):
        arcs = [(v, u) if rev else (u, v) for (u, v), rev in zip(edges, bits)]
        out, inc = adjacency(vertices, arcs)
        sources = [v for v in vertices if not inc[v]]
        if len(sources) != 1:
            continue
        source = sources[0]
        if source not in ports or any(not out[v] and v not in ports for v in vertices):
            continue
        if not dag(out, inc):
            continue
        counts[source, "acyclic"] += 1
        if any(frozenset((u, v)) not in exempt and reachable(out, u, v, (u, v))
               for u, v in arcs):
            continue
        counts[source, "accepted"] += 1
        accepted_example.add(frozenset(arcs))
    mapped_witness = frozenset((positions[u], positions[v]) for u, v in FORK_ARCS)
    assert mapped_witness in accepted_example
    assert [counts[p, "accepted"] != 0 for p in ports] == [True, False, False]
    return [(counts[p, "acyclic"], counts[p, "accepted"]) for p in ports]


def wire_check():
    # The unordered table must be exactly the Fano incidence graph minus 1--123.
    points = range(1, 8)
    lines = {tuple(sorted((a, b, a ^ b))) for a, b in combinations(points, 2)}
    expected = {frozenset((x, 100*i + 10*j + k)) for i, j, k in lines for x in (i, j, k)}
    expected.remove(frozenset((WIRE_ENTRY, WIRE_EXIT)))
    assert expected == {frozenset(edge) for edge in WIRE_ARCS}
    orientation(WIRE_VERTICES, WIRE_ARCS, (WIRE_ENTRY,), (WIRE_EXIT,))
    no_short_cycles(WIRE_VERTICES, list(WIRE_ARCS), 6)
    out, _ = adjacency(WIRE_VERTICES, list(WIRE_ARCS) + [(v, u) for u, v in WIRE_ARCS])
    frontier = {WIRE_ENTRY}
    for _ in range(4):
        frontier |= {v for u in frontier for v in out[u]}
    assert WIRE_EXIT not in frontier


def assignments(variables, clauses):
    for mask in product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, mask))
        if all(len({assignment[x] for x in c}) == 2 for c in clauses):
            yield assignment


def validate_graph(model):
    vertices = range(model["vertices"])
    edges = model["edges"]
    assert set(Counter(x for e in edges for x in e).values()) == {3}
    no_short_cycles(vertices, edges, 6)
    if "arcs" in model:
        arcs = model["arcs"]
        assert sorted(tuple(sorted(e)) for e in arcs) == edges
        orientation(vertices, arcs, (model["s"],), (model["t"],))


def reduction_check():
    yes_vars = tuple(range(1, 7))
    yes_clauses = [(1, 2, k) for k in range(3, 7)] + list(combinations(range(3, 7), 3))
    topology = build(yes_vars, yes_clauses)
    validate_graph(topology)
    num_yes = 0
    for a in assignments(yes_vars, yes_clauses):
        yes = build(yes_vars, yes_clauses, a)
        assert yes["edges"] == topology["edges"]
        validate_graph(yes)
        num_yes += 1
    assert num_yes > 0

    no_vars = tuple(range(1, 10))
    no_clauses = sorted({tuple(sorted((a, b, a ^ b)))
                         for a, b in combinations(range(1, 8), 2)})
    no_clauses += [(x, 8, 9) for x in range(1, 5)] + [(5, 6, 7)]
    assert not any(assignments(no_vars, no_clauses))
    no = build(no_vars, no_clauses)
    validate_graph(no)
    return num_yes, topology["vertices"], no["vertices"]


if __name__ == "__main__":
    rows = fork_check()
    assert rows == [(176, 4), (176, 0), (176, 0)], rows
    print(f"All {2**18} orientations checked; (acyclic signature, retained-edge-safe) counts {rows}")
    wire_check()
    num_yes, yes_vertices, no_vertices = reduction_check()
    print(f"Wire key and cubic girth checked; {num_yes} assignments on {yes_vertices} vertices")
    print(f"Unsatisfiable input checked across all assignments; {no_vertices}-vertex cubic output")
