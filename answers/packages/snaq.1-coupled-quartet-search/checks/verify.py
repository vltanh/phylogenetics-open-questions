"""Checks for the shared quartet recursion and exact candidate scoring."""

import json
import sys
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from quartets import Parent, QuartetOracle, profile_grid
import forests
from forests import level_two
import panel
from topologies import binary_topologies


def displayed_table(parents, tips):
    hybrids = [v for v, e in enumerate(parents) if len(e) == 2]
    quartets = tuple(combinations(range(len(tips)), 4))
    out = {q: [F(0)] * 3 for q in quartets}
    for choices in product((0, 1), repeat=len(hybrids)):
        switch = dict(zip(hybrids, choices, strict=True))
        weight = prod(parents[v][j].inheritance for v, j in switch.items())
        ancestors = [set() for _ in parents]
        ancestors[0] = {0}
        for v, edges in enumerate(parents[1:], start=1):
            ancestors[v] = {v} | ancestors[edges[switch.get(v, 0)].vertex]
        for quartet in quartets:
            # A deepest pair LCA determines a cherry of the induced rooted tree.
            pairs = ((0, 1), (0, 2), (0, 3), (2, 3), (1, 3), (1, 2))
            rank = [max(ancestors[tips[quartet[i]]] & ancestors[tips[quartet[j]]])
                    for i, j in pairs]
            out[quartet][rank.index(max(rank)) % 3] += weight
    return {q: tuple(cf) for q, cf in out.items()}


def reordered(parents, tips):
    order = []
    while len(order) < len(parents):
        ready = [i for i, e in enumerate(parents)
                 if i not in order and all(p.vertex in order for p in e)]
        order.append(max(ready))
    rank = {v: i for i, v in enumerate(order)}
    new = tuple(tuple(Parent(rank[e.vertex], e.survival, e.inheritance)
                      for e in reversed(parents[v])) for v in order)
    return new, tuple(rank[t] for t in tips)


def varied_networks():
    """Sample canonical shapes with stacks, shortcuts and boundary weights."""
    shapes = list(binary_topologies(4, 2))
    assert len(shapes) == 4530
    covered = set()
    for index, shape in enumerate(shapes[::137]):
        tips = tuple(range(len(shape) - 4, len(shape)))
        for v, row in enumerate(shape):
            if len(row) == 2:
                if any(len(shape[u]) == 2 for u in row):
                    covered.add("stack")
                if row[0] in shape[row[1]]:
                    covered.add("shortcut")
        def arc(v, j, u):
            x = F((v + index) % 5, 4)
            g = F(1) if len(shape[v]) == 1 else (x if j == 0 else 1-x)
            return Parent(u, F((v + j + index) % 7, 6), g)
        parents = tuple(tuple(arc(v, j, u) for j, u in enumerate(row))
                        for v, row in enumerate(shape))
        zero = tuple(tuple(Parent(e.vertex, F(0), e.inheritance) for e in row)
                     for row in parents)
        switched = displayed_table(zero, tips)
        for common in (False, True):
            assert switched == QuartetOracle(zero, common=common).table(tips)
            expected = forests.project(forests.complete(parents, tips, common), range(4))
            assert expected == QuartetOracle(parents, common=common).cf(tips)
    assert covered == {"stack", "shortcut"}


def main():
    forests.check()
    panel.check()
    varied_networks()
    simple = ((), (Parent(0, F(3, 5)),), (Parent(0, F(4, 5)),),
              (Parent(1, F(1, 2)),), (Parent(1, F(1, 3)),),
              (Parent(2, F(2, 3)),), (Parent(2, F(1, 4)),))
    assert QuartetOracle(simple).cf((3, 4, 5, 6)) == (F(17, 25), F(4, 25), F(4, 25))

    parents, tips = level_two()
    checks = []
    for common in (False, True):
        oracle = QuartetOracle(parents, common=common)
        table = oracle.table(tips)
        assert all(sum(row) == 1 and all(x > 0 for x in row) for row in table.values())
        other_parents, other_tips = reordered(parents, tips)
        assert table == QuartetOracle(other_parents, common=common).table(other_tips)
        two_individuals = (tips[0], tips[0], *tips[1:])
        assert all(sum(row) == 1 for row in oracle.table(two_individuals).values())
        assert len(oracle.cache) <= len(parents)**4
        checks.append({"common": common, "memo_states": len(oracle.cache),
                       "cf": [[str(x) for x in row] for row in table.values()]})

    no_ils, _ = level_two(F(0))
    exact = displayed_table(no_ils, tips)
    assert QuartetOracle(no_ils, common=True).table(tips) == exact
    assert QuartetOracle(no_ils).table(tips) == exact

    s = (0, 1, 2, 3)
    z = F(2, 5)
    exact_a = {s: (z, F(1, 5), z)}
    exact_b = {s: (F(1, 4), F(1, 2), F(1, 4))}
    distinct = [("A", exact_a), ("B", exact_b), ("C", exact_a)]
    assert profile_grid(distinct, {s: (4, 1, 4)}) == ({"A", "C"}, z**8/5)
    assert profile_grid(distinct, {s: (0, 7, 0)}) == ({"B"}, F(1, 128))
    print(json.dumps({"quartets": len(exact), "nmsc": checks, "no_ils":
                      [[str(x) for x in row] for row in exact.values()]}, indent=2))


if __name__ == "__main__":
    main()
