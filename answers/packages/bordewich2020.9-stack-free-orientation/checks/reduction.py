"""Check the reduction with arbitrary root positions using integer ranks in Z3."""
from itertools import product
from z3 import And, Bool, If, Implies, Int, Not, Or, Solver, Sum, sat, unsat
from orient import adjacency, sat_network


def solve(edges, prescribed=None):
    # Give the endpoints of the selected edge a new root parent. On all other
    # edges the earlier endpoint is the parent. No gadget roles enter the model.
    adj = adjacency(edges)
    time = {v: Int(f"t{v}") for v in adj}
    pick = {e: Bool(f"root{e}") for e in edges}
    ret = {v: Bool(f"ret{v}") for v in adj}
    z = Solver()
    z.add(Sum([If(b, 1, 0) for b in pick.values()]) == 1)
    if prescribed is not None:
        z.add(pick[prescribed])
    for i, neighbors in adj.items():
        assert len(neighbors) in (1, 3)
        count = Sum([If(Or(pick[tuple(sorted((i, j)))], time[j] < time[i]), 1, 0)
                     for j in neighbors])
        z.add(count == If(ret[i], 2, 1))
        if len(neighbors) == 1:
            z.add(Not(ret[i]))
    for (x, y), root in pick.items():
        z.add(Implies(Not(root), And(time[x] != time[y], Not(And(ret[x], ret[y])))))
    status = z.check()
    assert status in (sat, unsat)
    return status == sat


def check_witness(edges, bridge, arcs, expected=0):
    adj = adjacency(edges)
    root = max(adj) + 1
    adj[bridge[0]].remove(bridge[1])
    adj[bridge[1]].remove(bridge[0])
    adj[root] = set(bridge)
    for x in bridge:
        adj[x].add(root)
    incoming = {i: set() for i in adj}
    for x, y in arcs:
        assert y in adj[x] and (y, x) not in arcs
        incoming[y].add(x)
    assert sum(map(len, adj.values())) == 2*len(arcs)
    assert not incoming[root]
    for x in adj:
        if x != root:
            assert len(incoming[x]) in ((1,) if len(adj[x]) == 1 else (1, 2))
    assert sum(len(incoming[x]) == len(incoming[y]) == 2 for x, y in arcs) == expected
    seen = set()
    while len(seen) < len(adj):
        ready = {x for x in adj if x not in seen and incoming[x] <= seen}
        assert ready
        seen.update(ready)


def check(clauses):
    variables = sorted({abs(x) for clause in clauses for x in clause})
    e, b, _ = sat_network(clauses)
    adj = adjacency(e)
    assert len(adj) == 84*len(clauses) + 2
    assert sum(len(ns) == 1 for ns in adj.values()) == 14*len(clauses) + 2
    yes = False
    for bits in product((False, True), repeat=len(variables)):
        assignment = dict(zip(variables, bits))
        failed = sum(not any(assignment[abs(x)] != (x < 0) for x in row)
                     for row in clauses)
        graph, bridge, arcs = sat_network(clauses, assignment, allow_stacks=bool(failed))
        assert set(graph) == set(e) and bridge == b
        check_witness(graph, bridge, arcs, 2*failed)
        if not failed:
            yes = True
    assert solve(e) == solve(e, tuple(sorted(b))) == yes, clauses
    print("Agreement for", clauses, yes, flush=True)


if __name__ == '__main__':
    check([(1, 2, 3)])
    check([(1, 1, 1), (-1, -1, -1)])
    check([(1, -1, 1), (-2, 1, -2), (-1, 2, 2)])
    check([(1, 2, 1), (-1, 2, -1), (1, -2, 1), (-1, -2, -1)])
    check(list(product((1, -1), (2, -2), (3, -3))))
