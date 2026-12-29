"""Recover cover and shortcut arcs under the hypotheses of the paper."""
from collections import Counter
import json
import sys


def recover(rows, *, shortcuts=True):
    """Vertices are (cluster, number of strictly lower copies)."""
    mult = Counter(frozenset(row) for row in rows)
    vertices = [(c, i) for c, n in mult.items() for i in range(n)]
    if not vertices or frozenset() in mult:
        raise ValueError("Expected nonempty leaf sets")

    def above(u, v):
        return v[0] < u[0] or (u[0] == v[0] and v[1] < u[1])

    down = {u: {v for v in vertices if above(u, v)} for u in vertices}
    arcs = {(u, v) for u in vertices for v in down[u]
            if all(v not in down[z] for z in down[u])}
    if not shortcuts:
        return arcs
    incoming = Counter(v for _, v in arcs)
    outgoing = Counter(u for u, _ in arcs)
    marks = {v for v in vertices if incoming[v] <= 1 and outgoing[v] == 1}
    starts = set()
    for v in sorted(marks, key=lambda x: len(down[x])):
        if v in starts:
            continue
        ancestors = {u for u in marks if v in down[u]}
        nearest = [u for u in ancestors if ancestors - {u} <=
                   {w for w in ancestors if u in down[w]}]
        if len(nearest) != 1 or (nearest[0], v) in arcs:
            raise ValueError("No admissible nearest marked ancestor")
        u = nearest[0]
        starts.add(u)
        arcs.add((u, v))
    return arcs


if __name__ == "__main__":
    data = json.load(sys.stdin)
    arcs = recover(data["rows"], shortcuts=data.get("shortcuts", True))

    def node(x):
        return sorted(x[0]), x[1]

    print(json.dumps(sorted((node(u), node(v)) for u, v in arcs)))
