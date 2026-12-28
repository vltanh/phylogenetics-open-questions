"""Literal ghost-completion construction, using only the Python standard library.

Vertices/arcs have separate identifiers; parallel arcs are deliberately retained.
Input JSON: parent (root has -1), event (L/S/D/H), species (null internally),
transfer (Boolean on the incoming edge, false at the root).
"""
from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction


def prepare(data):
    p, ev, species, tr = (data[k] for k in ("parent", "event", "species", "transfer"))
    n = len(p)
    assert all(len(a) == n for a in (ev, species, tr))
    roots = [v for v in range(n) if p[v] == -1]
    assert len(roots) == 1
    root = roots[0]
    children = [[] for _ in p]
    for v in range(n):
        if v != root:
            assert 0 <= p[v] < n and p[v] != v
            children[p[v]].append(v)
    depth = {}
    order = []
    todo = [(root, 0)]
    while todo:
        v, d = todo.pop()
        assert v not in depth, "not a rooted tree"
        depth[v] = d
        order.append(v)
        todo.extend((c, d + 1) for c in children[v])
    assert len(order) == n
    assert not tr[root] and ev[root] != "L"
    support = {}
    witness = {}
    for v in reversed(order):
        if not children[v]:
            assert ev[v] == "L" and species[v] is not None
            support[v] = {species[v]}
            witness[v] = v
        else:
            assert ev[v] in ("S", "D", "H") and len(children[v]) >= 2
            vertical = [c for c in children[v] if not tr[c]]
            cross = [c for c in children[v] if tr[c]]
            assert vertical
            assert bool(cross) == (ev[v] == "H")
            support[v] = set().union(*(support[c] for c in vertical))
            witness[v] = witness[vertical[0]]
    return root, children, depth, order, support, witness


def observed(data):
    root, ch, depth, order, support, witness = prepare(data)
    if not any(data["transfer"]):
        return False
    for v in order:
        if data["event"][v] == "S" and not any(
            support[a].isdisjoint(support[b])
            for a in ch[v] for b in ch[v] if a != b
        ):
            return False
        if data["transfer"][v] and not support[v].isdisjoint(support[data["parent"][v]]):
            return False
    return True


def construct(data):
    root, ch, depth, order, support, witness = prepare(data)
    assert observed(data), "the observability promise is not satisfied"
    p, ev, species, tr = (data[k] for k in ("parent", "event", "species", "transfer"))
    leaves = [v for v in order if ev[v] == "L"]
    transfers = [v for v in order if tr[v]]
    labels = sorted({species[v] for v in leaves})
    ghost = {v: species[witness[p[v]]] for v in transfers}
    counts = Counter([species[v] for v in leaves] + list(ghost.values()))
    plant, crown = ("plant",), ("crown",)
    nodes = {plant, crown}
    nodes.update(("inner", v) for v in order if ev[v] != "L")
    nodes.update(("tip", s) for s in labels)
    nodes.update(("joint", s) for s in labels if counts[s] >= 2)

    def target(s):
        return ("joint", s) if counts[s] >= 2 else ("tip", s)

    arcs = {("stem",): (plant, crown)}
    for v in order:
        tail = crown if v == root or tr[v] else ("inner", p[v])
        head = target(species[v]) if ev[v] == "L" else ("inner", v)
        arcs["original", v] = tail, head
    for v in transfers:
        arcs["ghost", v] = ("inner", p[v]), target(ghost[v])
    for s in labels:
        if counts[s] >= 2:
            arcs["terminal", s] = ("joint", s), ("tip", s)
    placement = {
        v: ("node", ("tip", species[v])) if ev[v] == "L"
        else ("node", ("inner", v)) if ev[v] == "S"
        else ("arc", ("original", v)) for v in order
    }
    maximum = max(depth.values())
    gene_time = {
        v: Fraction(2 * maximum + 5 if ev[v] == "L" else 2 * depth[v] + 2)
        for v in order
    }
    node_time = {plant: Fraction(-1), crown: Fraction(0)}
    node_time.update({("inner", v): Fraction(2 * depth[v] + 2) + (Fraction(0) if ev[v] == "S" else Fraction(1, 2))
                      for v in order if ev[v] != "L"})
    node_time.update({("joint", s): Fraction(2 * maximum + 4) for s in labels if counts[s] >= 2})
    node_time.update({("tip", s): Fraction(2 * maximum + 5) for s in labels})
    return dict(nodes=nodes, arcs=arcs, placement=placement, gene_time=gene_time,
                node_time=node_time, ghost=ghost, counts=counts, labels=labels,
                support=support, root=root, children=ch, depth=depth)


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
    r = result or construct(data)
    nodes, arcs = r["nodes"], r["arcs"]
    indeg = Counter(v for u, v in arcs.values())
    outdeg = Counter(u for u, v in arcs.values())
    for v in nodes:
        if v[0] == "plant": assert (indeg[v], outdeg[v]) == (0, 1)
        elif v[0] == "tip": assert (indeg[v], outdeg[v]) == (1, 0)
        elif v[0] == "joint": assert indeg[v] >= 2 and outdeg[v] == 1
        else: assert indeg[v] == 1 and outdeg[v] >= 2
    assert all(r["node_time"][u] < r["node_time"][v] for u, v in arcs.values())
    reach, adj = closure(nodes, arcs.values())
    assert reach[("plant",)] == nodes
    posnodes = [("node", v) for v in nodes] + [("arc", a) for a in arcs]
    posedg = [(x, y) for a, (u, v) in arcs.items()
              for x, y in [(("node", u), ("arc", a)), (("arc", a), ("node", v))]]
    pre, _ = closure(posnodes, posedg)
    p, ev, species, tr = (data[k] for k in ("parent", "event", "species", "transfer"))
    vertical, _ = closure(range(len(p)), [(p[v], v) for v in range(len(p)) if p[v] >= 0 and not tr[v]])
    mu, gt, nt = r["placement"], r["gene_time"], r["node_time"]
    for u in range(len(p)):
        if ev[u] != "L":
            assert {s for s in r["labels"] if ("tip", s) in reach["inner", u]} == r["support"][u]
            for v in range(len(p)):
                if ev[v] != "L":
                    assert ((("inner", v) in reach["inner", u]) == (v in vertical[u]))
        if ev[u] == "L":
            assert mu[u] == ("node", ("tip", species[u])) and gt[u] == nt["tip", species[u]]
        elif ev[u] == "S":
            assert gt[u] == nt["inner", u]
            heads = [arcs[a][1] if typ == "arc" else a for typ, a in (mu[c] for c in r["children"][u])]
            successors = adj["inner", u]
            assert any(x != y and hx in reach[x] and hy in reach[y]
                       for x in successors for y in successors for hx in heads for hy in heads)
        else:
            a, b = arcs["original", u]
            assert nt[a] < gt[u] < nt[b]
        for v in vertical[u] - {u}:
            assert mu[v] in pre[mu[u]] and mu[u] != mu[v]
        if p[u] >= 0:
            assert gt[p[u]] < gt[u]
            if tr[u]:
                assert mu[u] not in pre[mu[p[u]]] and mu[p[u]] not in pre[mu[u]]
                for a in [("original", u), ("original", p[u])]:
                    x, y = arcs[a]
                    assert nt[x] < gt[p[u]] < nt[y]
    g = sum(e == "L" for e in ev)
    t = sum(tr)
    s = len(r["labels"])
    hybrids = sum(indeg[v] >= 2 for v in nodes)
    excess = sum(max(indeg[v] - 1, 0) for v in nodes)
    assert hybrids <= s and excess == g + t - s
    assert excess == len(arcs) - len(nodes) + 1
    return dict(vertices=len(nodes), arcs=len(arcs), hybrids=hybrids, excess=excess,
                parallel_arcs=len(arcs) - len(set(arcs.values())))


def export(data):
    r = construct(data)
    stats = validate(data, r)
    return dict(status="Partial", model="parallel arcs permitted; strictly dated DAG",
                vertices=[dict(id=list(v), time=str(r["node_time"][v])) for v in sorted(r["nodes"], key=str)],
                arcs=[dict(id=list(a), tail=list(u), head=list(v)) for a, (u, v) in r["arcs"].items()],
                placement=[dict(gene=v, position=mu, time=str(r["gene_time"][v])) for v, mu in r["placement"].items()],
                statistics=stats)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="Input event-labelled rooted tree JSON")
    args = parser.parse_args()
    with open(args.input) as f:
        print(json.dumps(export(json.load(f)), indent=2))
