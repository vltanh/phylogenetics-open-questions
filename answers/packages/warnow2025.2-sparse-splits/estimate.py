"""Exact estimation from masked binary split calls on labelled level-1 networks."""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import permutations, product
import json


def skeletons(n, girth):
    """Grow every labelled tree with no internal degree-two vertices."""
    def visit(k, edges, degree):
        missing = sum(girth - d for d in degree.values() if 3 < d < girth)
        if missing > n - k:
            return
        if k == n:
            yield edges, degree
            return
        for u in degree:
            yield from visit(k + 1, edges + ((u, k),), {**degree, u: degree[u] + 1})
        w = n + len(degree)
        for i, (u, v) in enumerate(edges):
            rest = edges[:i] + edges[i+1:]
            yield from visit(k + 1, rest + ((u, w), (v, w), (k, w)), {**degree, w: 3})
    yield from visit(2, ((0, 1),), {})


def decorations(neighbors, girth):
    if len(neighbors) == 3:
        yield ()
    if len(neighbors) >= girth:
        for order in permutations(neighbors):
            # Start at the hybrid and choose one of the two traversals.
            if order[1] < order[-1]:
                yield order


def side(graph, u, v):
    """Return the component at v when the edge uv is cut."""
    found = {v}
    stack = [v]
    while stack:
        a = stack.pop()
        for b in graph[a]:
            if b != u and b not in found:
                found.add(b)
                stack.append(b)
    return found


@dataclass(frozen=True)
class Network:
    n: int
    cuts: tuple[int, ...]
    cycles: tuple[tuple[int, ...], ...]
    splits: tuple[int, ...]

    def topology(self):
        def block(bits):
            return [i for i in range(self.n) if bits & (1 << i)]
        return dict(cut_sides=[block(bits) for bits in self.cuts if bits.bit_count() > 1],
                    cycles_from_hybrid=[[block(bits) for bits in order] for order in self.cycles])


def networks(n, girth=5):
    """Encode a skeleton by bridge splits, with cyclic blocks starting at the hybrid."""
    if n < 2 or girth < 3:
        raise ValueError("Require n >= 2 and girth >= 3")
    full = (1 << n)-1

    def small(bits):
        return min((bits, bits ^ full), key=lambda x: (x.bit_count(), x))

    for edges, degree in skeletons(n, girth):
        adj = {v: [] for v in range(n + len(degree))}
        for u, v in edges:
            adj[u].append(v)
            adj[v].append(u)
        component = {(u, v): side(adj, u, v) for u in adj for v in adj[u]}
        masks = {a: sum(1 << i for i in members if i < n)
                 for a, members in component.items()}
        bridges = {small(masks[e]) for e in edges}
        positions = [(u, list(decorations(adj[u], girth))) for u in degree]
        for choice in product(*(ds for _, ds in positions)):
            possible = set(adj)
            cycles = []
            for (u, _), order in zip(positions, choice):
                if order:
                    possible -= component[u, order[0]]
                    ring = tuple(masks[u, v] for v in order)
                    cycles.append(min(ring, ring[:1] + ring[:0:-1]))
            if not possible:
                continue
            splits = bridges.copy()
            for ring in cycles:
                for walk in (ring[1:], ring[:0:-1]):
                    bits = ring[0]
                    for part in walk[:-1]:
                        bits |= part
                        splits.add(small(bits))
            yield Network(n, tuple(sorted(bridges)), tuple(sorted(cycles)), tuple(sorted(splits)))


def sample_groups(n, calls, model):
    if model == "columns":
        return [[j]*n for j in range(len(calls))]
    if model == "cells":
        return [[j*n+i for i in range(n)] for j in range(len(calls))]
    if (not isinstance(model, list) or len(model) != len(calls)
            or any(not isinstance(row, list) or len(row) != n for row in model)
            or any(type(g) is not int or g < 0 for row in model for g in row)):
        raise ValueError("groups must be columns, cells or an aligned array of nonnegative integers")
    return model


def fit(net, calls, model):
    """Minimize the number of charged groups and record a completion."""
    n = net.n
    full = (1 << n) - 1
    labels = sample_groups(n, calls, model)
    orientation = [a for b in net.splits for a in (b, b ^ full)]
    known = [(sum(1 << i for i, c in enumerate(x) if c != '?'),
              sum(1 << i for i, c in enumerate(x) if c == '1')) for x in calls]
    local = model in ('columns', 'cells')
    selected = []
    paid = set()
    states = {frozenset(): ()}
    for (mask, ones), row in zip(known, labels):
        options = {}
        for bits in orientation:
            bad = (bits ^ ones) & mask
            if bad == 0:
                options = {frozenset(): bits}
                break
            bad_groups = frozenset(row[i] for i in range(n) if bad & (1 << i))
            options.setdefault(bad_groups, bits)
        if local:
            opt = min(options, key=len)
            selected.append(options[opt])
            paid.update(opt)
            continue
        merged = {s | t: panel + (bits,) for s, panel in states.items()
                  for t, bits in options.items()}
        states = {s: panel for s, panel in merged.items() if not any(t < s for t in merged)}
    if not local:
        charged = min(states, key=lambda x: (len(x), sorted(x)))
        selected = states[charged]
        paid = charged
    witnesses = [''.join(str((bits >> i) & 1) for i in range(n)) for bits in selected]
    return dict(cost=len(paid), charged=sorted(paid), completion=witnesses)


def estimate(n, calls, groups="columns", girth=5, budget=None, all_fits=False):
    """Report the minimum-reticulation estimate and intersections over all feasible fits."""
    if type(n) is not int or n < 2 or type(girth) is not int or girth < 3:
        raise ValueError("n and girth must be integers with n >= 2 and girth >= 3")
    if budget is not None and (type(budget) is not int or budget < 0):
        raise ValueError("budget must be a nonnegative integer")
    if not isinstance(calls, list) or any(not isinstance(x, str) or len(x) != n
                                         or set(x) - set('01?') for x in calls):
        raise ValueError("calls must be strings over 0, 1 and ? of length n")
    sample_groups(n, calls, groups)
    feasible = []
    best_cost = None
    for net in networks(n, girth):
        witness = fit(net, calls, groups)
        cost = witness["cost"]
        if best_cost is None or cost < best_cost:
            best_cost = cost
            if budget is None:
                feasible.clear()
        if cost <= (best_cost if budget is None else budget):
            feasible.append((net, witness))
    report = dict(minimum_errors=best_cost, budget=budget, feasible=len(feasible))
    if not feasible:
        return report
    feasible.sort(key=lambda pair: (len(pair[0].cycles), pair[1]["cost"],
                                    pair[0].cuts, pair[0].cycles))
    def describe(pair):
        net, witness = pair
        return dict(**net.topology(), **witness)
    def shared(attr):
        return set.intersection(*(set(getattr(net, attr)) for net, _ in feasible))
    def side_list(bits):
        return [i for i in range(n) if bits & (1 << i)]
    report.update(estimate=describe(feasible[0]),
                  min_reticulations=len(feasible[0][0].cycles),
                  max_reticulations=len(feasible[-1][0].cycles),
                  forced_splits=[side_list(x) for x in sorted(shared("splits"))
                                 if x.bit_count() > 1],
                  forced_cuts=[side_list(x) for x in sorted(shared("cuts"))
                               if x.bit_count() > 1],
                  forced_cycles=[[side_list(x) for x in ring] for ring in sorted(shared("cycles"))])
    if all_fits:
        report["fits"] = list(map(describe, feasible))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON object with n, calls and optional budget, groups, girth")
    parser.add_argument("--all", action="store_true", help="show completions for all feasible networks")
    args = parser.parse_args()
    with open(args.input, encoding="utf8") as f:
        print(json.dumps(estimate(**json.load(f), all_fits=args.all), indent=2))
