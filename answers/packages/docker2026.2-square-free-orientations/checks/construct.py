"""Girth-six cubic reduction from positive NAE-3-SAT to NT-st-Orientation."""

import argparse
from dataclasses import dataclass, field
import json
from pathlib import Path

FORK_VERTICES = ("v",) + tuple(f"{c}{i}" for i in (0, 1) for c in "abcdef")
PORTS = ("v", "a0", "a1")
FORK_EDGES = (
    tuple((f"{a}{i}", f"{b}{i}") for i in (0, 1)
          for a, b in ("ab", "cd", "ef", "ac", "ce", "bd", "df"))
    + (("b0", "b1"), ("e0", "e1"), ("f0", "v"), ("f1", "v"))
)
STRETCHED = {frozenset(edge) for edge in (("c0", "d0"), ("c1", "d1"), ("e0", "e1"))}
FORK_ARCS = tuple(
    arc for i in (0, 1) for arc in (
        (f"b{i}", f"a{i}"), (f"d{i}", f"c{i}"), (f"f{i}", f"e{i}"),
        (f"c{i}", f"a{i}"), (f"e{i}", f"c{i}"), (f"d{i}", f"b{i}"),
        (f"f{i}", f"d{i}"), ("v", f"f{i}"),
    )
) + (("b1", "b0"), ("e1", "e0"))
WIRE_VERTICES = (1, 2, 3, 4, 5, 6, 7, 123, 145, 167, 246, 257, 347, 356)
WIRE_ARCS = (
    (123, 2), (123, 3),
    (2, 246), (2, 257), (3, 347), (3, 356),
    (246, 4), (246, 6), (257, 5), (257, 7),
    (347, 4), (356, 5),
    (6, 356), (7, 347),
    (4, 145), (5, 145), (6, 167), (7, 167),
    (145, 1), (167, 1),
)
WIRE_ENTRY, WIRE_EXIT = 123, 1


@dataclass
class Builder:
    arcs: list = field(default_factory=list)
    next_id: int = 0

    def vertices(self, labels):
        vertices = {label: self.next_id + i for i, label in enumerate(labels)}
        self.next_id += len(vertices)
        return vertices

    def wire(self, left, right, reverse=False):
        vertices = self.vertices(WIRE_VERTICES)
        arcs = ([(left, vertices[WIRE_ENTRY])]
                + [(vertices[u], vertices[v]) for u, v in WIRE_ARCS]
                + [(vertices[WIRE_EXIT], right)])
        self.arcs.extend((v, u) if reverse else (u, v) for u, v in arcs)

    def fork(self, reversed_arcs):
        vertices = self.vertices(FORK_VERTICES)
        for before, after in FORK_ARCS:
            u, v = (after, before) if reversed_arcs else (before, after)
            if frozenset((u, v)) in STRETCHED:
                self.wire(vertices[before], vertices[after], reversed_arcs)
            else:
                self.arcs.append((vertices[u], vertices[v]))
        return tuple(vertices[p] for p in PORTS)

    def link(self, u, v, reversed_arcs):
        self.wire(u, v, reversed_arcs)

    def fan(self, ports, count, reverse):
        """Grow the supplied outlets, or grow inlets when reverse is true."""
        outlets = list(ports)
        while len(outlets) < count:
            outlet = outlets.pop()
            central, a0, a1 = self.fork(reverse)
            self.link(outlet, central, reverse)
            outlets.extend((a0, a1))
        return outlets


def build(variables, clauses, values=None):
    """Return cubic graph topology, terminal labels, and optional orientation witness.

    The direction of each construction edge depends on values, but its
    actual undirected wire topology must be independent of values. The
    wire block uses a fixed labeling with an explicit reversal below.
    """
    variables = tuple(variables)
    clauses = [tuple(clause) for clause in clauses]
    if len(variables) < 3 or len(set(variables)) != len(variables):
        raise ValueError("List at least three distinct variables")
    if any(len(set(clause)) != 3 or len(clause) != 3
           or not set(clause) <= set(variables) for clause in clauses):
        raise ValueError("Each clause must have three distinct listed variables")
    if any(sum(v in clause for clause in clauses) != 4 for v in variables):
        raise ValueError("Each variable must occur in exactly four clauses")
    if values is not None:
        if set(values) != set(variables) or any(type(v) is not bool for v in values.values()):
            raise ValueError("The assignment must provide a Boolean for every variable")
        if any(len({values[v] for v in clause}) != 2 for clause in clauses):
            raise ValueError("The assignment does not NAE-satisfy all clauses")

    builder = Builder()
    ends = builder.vertices(("s", "t"))
    s, t = ends["s"], ends["t"]
    source = builder.fan([s] * 3, len(variables), False)
    sink = builder.fan([t] * 3, len(variables), True)
    outlets = {}
    for i, name in enumerate(variables):
        p, p0, p1 = builder.fork(False)
        q, q0, q1 = builder.fork(True)
        u = builder.vertices(("u",))["u"]
        builder.link(source[i], p, False)
        builder.link(q, sink[i], False)
        builder.link(p0, u, False)
        builder.link(u, q0, False)
        builder.link(p1, q1, False)
        rev = values is not None and not values[name]
        center, a0, a1 = builder.fork(rev)
        builder.link(u, center, rev)
        outlets[name] = iter(builder.fan((a0, a1), 4, rev))
    for clause in clauses:
        node = builder.vertices(("clause",))["clause"]
        for name in clause:
            builder.link(next(outlets[name]), node,
                         values is not None and not values[name])
    edges = sorted(tuple(sorted(arc)) for arc in builder.arcs)
    result = {"vertices": builder.next_id, "edges": edges, "s": s, "t": t}
    if values is not None:
        result["arcs"] = builder.arcs
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    args = parser.parse_args()
    data = json.loads(args.instance.read_text())
    print(json.dumps(build(data["variables"], data["clauses"], data.get("assignment"))))


if __name__ == "__main__":
    main()
