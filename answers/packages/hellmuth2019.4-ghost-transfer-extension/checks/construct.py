"""Construct a dated species network and check its placement and landing arcs.

Input fields are parallel arrays indexed by the gene vertices. The root has
parent -1. Events are L, S, D or H. Species labels are integers or strings on
the leaves. A true transfer flag marks the edge entering its vertex.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
import json


FIELDS = ("parent", "event", "species", "transfer")
MODELS = ("auto", "paired", "terminal", "ghost")
PLANT = ("plant",)
CROWN = ("crown",)


def prepare(data):
    """Validate the tree and compute a vertical leaf witness for each support."""
    if not isinstance(data, dict) or not all(isinstance(data.get(k), list) for k in FIELDS):
        raise ValueError("Expected parent, event, species and transfer arrays")
    p, ev, species, tr = (data[k] for k in FIELDS)
    n = len(p)
    if any(len(a) != n for a in (ev, species, tr)):
        raise ValueError("The input arrays must have equal lengths")
    if any(type(a) is not int or a < -1 or a >= n for a in p) or p.count(-1) != 1:
        raise ValueError("Each parent must index a vertex except -1 at the unique root")
    if any(type(t) is not bool for t in tr):
        raise ValueError("Expected Boolean transfer flags")
    root = p.index(-1)
    if tr[root] or ev[root] == "L":
        raise ValueError("The root must be internal with no incoming transfer")
    children = [[] for _ in p]
    for v, u in enumerate(p):
        if v != root:
            children[u].append(v)
    depth = {root: 0}
    order = [root]
    for u in order:
        for v in children[u]:
            order.append(v)
            depth[v] = depth[u] + 1
    if len(order) != n:
        raise ValueError("Every vertex must be reachable from the root")
    support, witness = {}, {}
    for v in reversed(order):
        if not children[v]:
            if ev[v] != "L" or type(species[v]) not in (int, str):
                raise ValueError(f"Vertex {v} needs a leaf event and a species label")
            support[v] = {species[v]}
            witness[v] = v
        else:
            if ev[v] not in ("S", "D", "H") or len(children[v]) < 2:
                raise ValueError(f"Invalid event or child count at internal vertex {v}")
            vertical = [c for c in children[v] if not tr[c]]
            if not vertical or (len(vertical) < len(children[v])) != (ev[v] == "H"):
                raise ValueError(f"Invalid marking of the children of vertex {v}")
            support[v] = set().union(*(support[c] for c in vertical))
            witness[v] = witness[vertical[0]]
    return root, children, depth, order, support, witness


def conditions(data, tree):
    """Identify an obstructing recipient leaf or speciation when one exists."""
    p, ev, species, tr = (data[k] for k in FIELDS)
    _, ch, _, order, support, _ = tree
    conflict = next((v for v in order if tr[v] and ev[v] == "L"
                     and species[v] in support[p[v]]), None)
    narrow = next((v for v in order if ev[v] == "S" and len(support[v]) < 2), None)
    obs = (any(tr)
           and all(support[v].isdisjoint(support[p[v]]) for v in order if tr[v])
           and all(any(support[a].isdisjoint(support[b]) for a in ch[v] for b in ch[v])
                   for v in order if ev[v] == "S"))
    return conflict, narrow, obs


def observed(data):
    return conditions(data, prepare(data))[2]


def terminal(p, ev, species, tr, tree, labels, times, branch_day, maximum):
    """Form fronts, choose gate levels and coalesce equal endpoint pairs."""
    root, ch, _, order, _, _ = tree
    front = {}
    retained = set()
    for u in reversed(order):
        if ev[u] == "L":
            front[u] = ("species", species[u])
            continue
        below = {front[v] for v in ch[u] if not tr[v]}
        if len(below) == 1:
            front[u] = next(iter(below))
        else:
            front[u] = ("inner", u)
            retained.add(u)
            times[front[u]] = branch_day[u]
    arcs = {}
    tops = [root] + [v for v in order if tr[v]]
    if len(tops) == 1:
        attach = {root: PLANT}
    else:
        partner = next(u for u in tops[1:] if front[u] != front[root])
        attach = {root: ("gate", 0), partner: ("gate", 0)}
        rest = [u for u in tops[1:] if u != partner]
        attach.update({u: ("gate", i) for i, u in enumerate(rest, 1)})
        m = len(rest)
        times[PLANT] = Fraction(-m - 1)
        for i in range(m, -1, -1):
            gate = ("gate", i)
            times[gate] = Fraction(-i)
            arcs["gate", i] = (PLANT if i == m else ("gate", i + 1)), gate
    entry = {}
    sources = defaultdict(set)
    for v in order:
        if v in attach:
            entry[v] = attach[v]
        elif p[v] in retained:
            entry[v] = ("inner", p[v])
        else:
            entry[v] = entry[p[v]]
        if ev[v] == "L":
            sources[species[v]].add(entry[v])
    target = {}
    for s in labels:
        if len(sources[s]) == 1:
            target[s] = ("tip", s)
        else:
            target[s] = ("joint", s)
            arcs["terminal", s] = target[s], ("tip", s)
            times[target[s]] = Fraction(2 * maximum + 4)
    arrival, seen = {}, {}
    for v in order:
        token = front[v]
        aim = token if token[0] == "inner" else target[token[1]]
        edge = entry[v], aim
        arrival[v] = seen.setdefault(edge, ("arrival", v))
        arcs[arrival[v]] = edge
    return arcs, arrival


def construct(data, model="ghost"):
    """Construct a witness under the selected model's hypotheses."""
    if model not in MODELS:
        raise ValueError(f"Unknown model {model}")
    tree = prepare(data)
    root, ch, depth, order, support, witness = tree
    p, ev, species, tr = (data[k] for k in FIELDS)
    leaves = [v for v in order if ev[v] == "L"]
    transfers = [v for v in order if tr[v]]
    labels = sorted({species[v] for v in leaves}, key=repr)
    if len(labels) < 2:
        raise ValueError("The host requires at least two species")
    conflict, narrow, obs = conditions(data, tree)
    if conflict is not None:
        raise ValueError(f"Transferred leaf {conflict} occurs in the donor's support")
    if model == "auto":
        model = "terminal" if narrow is None else "paired"
    if model == "terminal" and narrow is not None:
        raise ValueError(f"Speciation {narrow} reaches only one species vertically")
    if model == "ghost" and not obs:
        raise ValueError("The ghost construction requires the observability conditions")
    maximum = max(depth.values())
    gene_time = {v: Fraction(2 * maximum + 5 if ev[v] == "L" else 2 * depth[v] + 2)
                 for v in order}
    branch_day = {v: Fraction(2 * depth[v] + 2) + (0 if ev[v] == "S" else Fraction(1, 2))
                  for v in order}
    times = {PLANT: Fraction(-1)}
    times.update({("tip", s): Fraction(2 * maximum + 5) for s in labels})
    ghost = {}
    counts = Counter(species[v] for v in leaves)
    if model == "terminal":
        arcs, arrival = terminal(p, ev, species, tr, tree, labels, times, branch_day, maximum)
    else:
        times[CROWN] = Fraction(0)
        arcs = {("stem",): (PLANT, CROWN)}
        arrival = {v: ("original", v) for v in order}
        if model == "ghost":
            ghost = {v: species[witness[p[v]]] for v in transfers}
            counts.update(ghost.values())

            def target(s):
                return ("joint", s) if counts[s] >= 2 else ("tip", s)

            for v in transfers:
                arcs["ghost", v] = ("inner", p[v]), target(ghost[v])
            for s in labels:
                if counts[s] >= 2:
                    arcs["terminal", s] = target(s), ("tip", s)
                    times[target(s)] = Fraction(2 * maximum + 4)
        else:
            for s in labels:
                upper, lower = ("upper", s), ("lower", s)
                times[upper] = Fraction(2 * maximum + 3)
                times[lower] = Fraction(2 * maximum + 4)
                arcs["crown", s] = CROWN, upper
                arcs["chain", s] = upper, lower
                arcs["terminal", s] = lower, ("tip", s)
            for v in leaves:
                arcs["up", v] = ("inner", v), ("upper", species[v])
                arcs["down", v] = ("inner", v), ("lower", species[v])
            for u in order:
                if ev[u] == "H":
                    arcs["donor", u] = ("inner", u), ("upper", species[witness[u]])
        for v in order:
            tail = CROWN if v == root or tr[v] else ("inner", p[v])
            if model == "ghost" and ev[v] == "L":
                head = target(species[v])
            else:
                head = ("inner", v)
                times[head] = branch_day[v]
            arcs[arrival[v]] = tail, head
    placement = {v: ("node", ("tip", species[v])) if ev[v] == "L"
                 else ("node", ("inner", v)) if ev[v] == "S"
                 else ("arc", arrival[v]) for v in order}
    landing = {v: arrival[v] for v in transfers}
    return dict(model=model, nodes=set(times), arcs=arcs, placement=placement,
                gene_time=gene_time, node_time=times, landing=landing, ghost=ghost,
                counts=counts, labels=labels, support=support, root=root, children=ch,
                depth=depth)


def closure(nodes, edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
    reach = {}
    for u in nodes:
        seen = {u}
        todo = [u]
        while todo:
            x = todo.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    todo.append(y)
        reach[u] = seen
    return reach, adj


def validate(data, result=None):
    """Check incidences, orders, dates and supports directly on the witness."""
    if not __debug__:
        raise RuntimeError("Run without Python optimization to enable integrity checks")
    r = construct(data) if result is None else result
    model, nodes, arcs = r["model"], r["nodes"], r["arcs"]
    p, ev, species, tr = (data[k] for k in FIELDS)
    order = range(len(p))
    labels = Counter(species[u] for u in order if ev[u] == "L")
    tips = {("tip", s) for s in labels}
    assert len(labels) >= 2 and set(r["labels"]) == set(labels)
    mu, gt, nt, landing = r["placement"], r["gene_time"], r["node_time"], r["landing"]
    assert set(mu) == set(gt) == set(order)
    assert nodes == set(nt) and PLANT in nodes and tips <= nodes
    assert set(landing) == {v for v in order if tr[v]}
    assert all(x in nodes and y in nodes and nt[x] < nt[y] for x, y in arcs.values())
    indeg = Counter(y for x, y in arcs.values())
    outdeg = Counter(x for x, y in arcs.values())
    reach, adj = closure(nodes, arcs.values())
    assert reach[PLANT] == nodes and (indeg[PLANT], outdeg[PLANT]) == (0, 1)
    crown, = adj[PLANT]
    assert indeg[crown] == 1 and outdeg[crown] >= 2
    for x in nodes - {PLANT}:
        if x in tips:
            assert (indeg[x], outdeg[x]) == (1, 0)
        elif indeg[x] == 1:
            assert outdeg[x] >= 2
        else:
            assert indeg[x] >= 2 and outdeg[x] == 1
            if model != "paired":
                assert adj[x] <= tips
    positions = [("node", v) for v in nodes] + [("arc", a) for a in arcs]
    steps = [(x, y) for a, (u, v) in arcs.items()
             for x, y in [(("node", u), ("arc", a)), (("arc", a), ("node", v))]]
    above, _ = closure(positions, steps)
    vertical, ch = closure(order, [(p[v], v) for v in order if p[v] != -1 and not tr[v]])

    def head(pos):
        assert pos in above
        return pos[1] if pos[0] == "node" else arcs[pos[1]][1]

    def inside(arc, t):
        x, y = arcs[arc]
        return nt[x] < t < nt[y]

    for u in order:
        expected = {species[v] for v in vertical[u] if ev[v] == "L"}
        assert expected == {s for s in labels if ("tip", s) in reach[head(mu[u])]}
        if model == "ghost" and ev[u] != "L":
            for v in order:
                if ev[v] != "L":
                    assert (("inner", v) in reach["inner", u]) == (v in vertical[u])
        if ev[u] == "L":
            assert mu[u] == ("node", ("tip", species[u])) and gt[u] == nt[mu[u][1]]
        elif ev[u] == "S":
            assert mu[u][0] == "node" and gt[u] == nt[mu[u][1]]
            paths = {(x, v) for x in adj[mu[u][1]] for v in ch[u]
                     if head(mu[v]) in reach[x]}
            assert any(x != y and v != w for x, v in paths for y, w in paths)
        else:
            assert mu[u][0] == "arc" and inside(mu[u][1], gt[u])
        for v in vertical[u] - {u}:
            assert mu[v] in above[mu[u]]
            if mu[v] == mu[u]:
                assert model == "terminal" and mu[u][0] == "arc"
        if p[u] != -1:
            assert gt[p[u]] < gt[u]
        if tr[u]:
            donor, receiver = mu[p[u]], ("arc", landing[u])
            assert mu[u] not in above[donor] and donor not in above[mu[u]]
            assert mu[u] in above[receiver] and inside(landing[u], gt[p[u]])
            assert receiver not in above[donor] and donor not in above[receiver]

    g, s = sum(labels.values()), len(labels)
    hybrids = sum(indeg[v] >= 2 for v in nodes)
    excess = sum(max(indeg[v] - 1, 0) for v in nodes)
    parallel = len(arcs) - len(set(arcs.values()))
    assert excess == len(arcs) - len(nodes) + 1
    if model == "ghost":
        assert hybrids <= s and excess == g + sum(tr) - s
    elif model == "terminal":
        assert not parallel and hybrids <= sum(m >= 2 for m in labels.values())
        assert excess <= g - s
    else:
        assert model == "paired" and not parallel
        assert hybrids == 2 * s and excess == 2 * g + ev.count("H")
    return dict(vertices=len(nodes), arcs=len(arcs), hybrids=hybrids, excess=excess,
                parallel_arcs=parallel)


def export(data, model="auto"):
    r = construct(data, model)
    stats = validate(data, r)
    return dict(model=r["model"],
                vertices=[dict(id=v, time=str(r["node_time"][v]))
                          for v in sorted(r["nodes"], key=repr)],
                arcs=[dict(id=a, tail=u, head=v) for a, (u, v) in r["arcs"].items()],
                placement=[dict(gene=v, position=mu, time=str(r["gene_time"][v]))
                           for v, mu in r["placement"].items()],
                landing=[dict(recipient=v, arc=a) for v, a in r["landing"].items()],
                statistics=stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="event-labelled rooted tree in JSON")
    parser.add_argument("--model", choices=MODELS, default="auto")
    args = parser.parse_args()
    try:
        with open(args.input, encoding="utf-8") as f:
            print(json.dumps(export(json.load(f), args.model), indent=2))
    except ValueError as exc:
        parser.error(str(exc))
