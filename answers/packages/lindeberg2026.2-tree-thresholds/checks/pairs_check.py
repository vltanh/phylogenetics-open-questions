"""Compare binary optima with exhaustive networks, subset covers and interval profiles."""

from collections import Counter
from itertools import combinations, product
import json
from pathlib import Path
import random

from networks_check import check_witness, direct
from verify import labels, predicates, relation_returns
from networks import (Diagram, construct, cover_table, incidence, minimum_binary,
                      pair_table, problem, profiles)
from solve import solve


def binary_orders(n):
    """List binary diagrams in reverse topological order with sinks at the front."""
    optima = {}
    for size in range(n, n*(n-1)+2):
        options = [[tuple((u, v) for v in children)
                    for d in (1, 2) for children in combinations(range(u), d)]
                   for u in range(n, size)]
        for blocks in product(*options):
            arcs = sum(blocks, ())
            parents = Counter(v for _, v in arcs)
            children = Counter(u for u, _ in arcs)
            types = {(0, 2), (1, 0), (1, 2), (2, 1)} if n > 1 else {(0, 0)}
            if any((parents[v], children[v]) not in types for v in range(size)):
                continue
            if sum(not parents[v] for v in range(size)) != 1:
                continue
            loc, order, _ = direct(Diagram(size, arcs, tuple(range(n))))
            if set(loc) == set(labels(n)):
                optima.setdefault(order, size)
    return optima


def check_minimum(n, data, orders):
    closure = relation_returns(data[0], labels(n))
    best = min((size for order, size in orders.items()
                if predicates(order, closure, *data)), default=None)
    g = minimum_binary(problem(n, *data))
    assert (None if g is None else g.size) == best
    if g is not None:
        check_witness(g, n, 2, True, data)


def compare_orders():
    rng = random.Random(2857)
    for n in (1, 2, 3):
        orders = binary_orders(n)
        assert orders
        symbols = labels(n)
        rel = list(product(symbols, repeat=2))
        loops = [(p, p) for p in symbols]
        for order in orders:
            apart = [(p, q) for p, q in combinations(symbols, 2)
                     if (p, q) not in order and (q, p) not in order]
            check_minimum(n, (order, apart, []), orders)
        for _ in range(240):
            data = (loops + rng.sample(rel, rng.randrange(min(7, len(rel)+1))),
                    rng.sample(rel, rng.randrange(min(3, len(rel)+1))),
                    rng.sample(rel, rng.randrange(min(3, len(rel)+1))))
            check_minimum(n, data, orders)


def obstruction(i, mu, k):
    """Test local covers directly, without requiring the children to pass earlier tests."""
    closed = [s for s in range(1, i.root+1)
              if all(p & s != p or mu[p] & s == mu[p] for p in i.support)]
    for s in closed:
        options = [t for t in closed if t != s and t & s == t]
        obligations = [p for p in i.support if p & s == p and mu[p] != s]
        if not any(all(any(p & t == p for t in parts) for p in obligations)
                   for r in range(k+1) for parts in combinations(options, r)):
            return s
    return None


def compare_obstructions():
    n = 4
    pairs = list(combinations(range(n), 2))
    for include in product((False, True), repeat=len(pairs)):
        i = problem(n, [(p, p) for p, keep in zip(pairs, include) if keep])
        for mu in profiles(i):
            for k in (0, 1, 2, 3):
                blocked = obstruction(i, mu, k)
                table = cover_table(i, mu, k)
                assert (blocked is None) == (i.root in table)
                if blocked:
                    assert blocked not in table


def compare_tables():
    for n in range(1, 5):
        data = ([(p, p) for p in labels(n)], [], [])
        i = problem(n, *data)
        for mu in profiles(i):
            cover = cover_table(i, mu, 2)
            table = pair_table(i, mu)
            assert (i.root in cover) == (table is not None)
            if table is None:
                continue
            assert set(table) == set(mu.values())
            for t in (table, cover):
                g = construct(i, t, True)
                check_witness(g, n, 2, True, data)
                assert g.size == 2*(len(set(mu.values()))-n)+1
                marks, clusters = incidence(i, g)
                assert {p: clusters[v] for p, v in marks.items()} == mu


def intervals(n):
    raw, apart = [], []
    for p, q in product(labels(n), repeat=2):
        if q[0] <= p[0] and p[1] <= q[1]:
            raw.append((p, q))
        elif not (p[0] <= q[0] and q[1] <= p[1]):
            apart.append((p, q))
    return raw, apart, []


def sharp():
    for n in range(1, 11):
        data = intervals(n)
        g = minimum_binary(problem(n, *data))
        assert g.size == n*(n-1)+1
        check_witness(g, n, 2, True, data)
        loc, _, below = direct(g)
        for (x, y), v in loc.items():
            assert [j for j, leaf in enumerate(g.leaf) if leaf in below[v]] == list(range(x, y+1))
    spec = json.loads((Path(__file__).resolve().parents[1] / "examples/intervals.json").read_text())
    assert solve(spec, minimize=True)["minimum_vertices"] == 13
    try:
        solve({"leaves": ["a", "b"]}, minimize=True)
    except ValueError:
        pass
    else:
        raise AssertionError("missing pair accepted")


if __name__ == "__main__":
    compare_orders()
    compare_obstructions()
    compare_tables()
    sharp()
    print("PASS binary minima, named cluster covers and sharp interval orders")
