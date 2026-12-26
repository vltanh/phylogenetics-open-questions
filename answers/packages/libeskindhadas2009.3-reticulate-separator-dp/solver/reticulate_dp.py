#!/usr/bin/env python3
"""Exact fixed-host-time reticulate cophylogeny by concrete factor elimination.

The default score is the shortest-distance formula of Libeskind-Hadas and
Charleston (2009), Section 3.1. Distinct first arcs certify codivergence
admissibility separately from those shortest distances. No scoring oracle or
third-party dependency is used. Costs are nonnegative integers; scale rational
costs by a common denominator. None represents infeasibility.
"""
from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass
from itertools import permutations, product
import json
from pathlib import Path
from typing import Any


@dataclass(frozen=True, order=True)
class State:
    edge: int
    time: int


@dataclass
class Factor:
    scope: tuple[str, ...]
    table: dict[tuple[int, ...], int]

    def value(self, assignment: dict[str, int]) -> int | None:
        return self.table.get(tuple(assignment[v] for v in self.scope))


class Instance:
    def __init__(self, data: dict[str, Any]):
        self.data = data
        self.htime = dict(data['host_times'])
        self.hnodes = tuple(self.htime)
        self.edges = tuple(tuple(e) for e in data['host_edges'])
        self.children = {v: tuple(cs) for v, cs in data['parasite_children'].items()}
        self.nodes = tuple(self.children)
        self.windows = {v: tuple(w) for v, w in data['parasite_windows'].items()}
        self.tips = dict(data['tip_map'])
        self.weights = tuple(data.get('costs', [0, 1, 1, 1]))
        self.endpoint_policy = data.get('endpoint_policy', 'degree')
        if self.endpoint_policy not in ('degree', 'divergence'):
            raise ValueError('endpoint_policy must be degree or divergence')
        if len(self.weights) != 4 or any(type(w) is not int or w < 0 for w in self.weights):
            raise ValueError('four nonnegative integer costs are required')
        if any(type(t) is not int or t < 1 for t in self.htime.values()):
            raise ValueError('host times must be positive integers')
        for vertex, (lo, hi) in data.get('host_windows', {}).items():
            if vertex not in self.htime or not lo <= self.htime[vertex] <= hi:
                raise ValueError('host date outside its window')
        if len(set(self.edges)) != len(self.edges):
            raise ValueError('parallel duplicate host arcs are not supported')
        self.out = {v: [] for v in self.hnodes}
        for e, (u, v) in enumerate(self.edges):
            if u not in self.htime or v not in self.htime or self.htime[u] >= self.htime[v]:
                raise ValueError('each host arc must have strictly increasing dates')
            self.out[u].append(e)
        if set(self.windows) != set(self.nodes):
            raise ValueError('every parasite vertex needs a window')
        for v, cs in self.children.items():
            if len(set(cs)) != len(cs) or any(q not in self.children for q in cs):
                raise ValueError('invalid parasite children')
            a, b = self.windows[v]
            if type(a) is not int or type(b) is not int or not 1 <= a <= b:
                raise ValueError('parasite windows must be nonempty integer intervals')
        if set(self.tips) != {v for v in self.nodes if not self.children[v]}:
            raise ValueError('the tip map must map precisely the parasite tips')
        if any(h not in self.out or self.out[h] for h in self.tips.values()):
            raise ValueError('parasite tips must map to host tips')
        indegree = {v: 0 for v in self.nodes}
        for cs in self.children.values():
            for q in cs:
                indegree[q] += 1
        pending = indegree.copy()
        queue = deque(v for v in self.nodes if not pending[v])
        self.topological = []
        while queue:
            v = queue.popleft()
            self.topological.append(v)
            for q in self.children[v]:
                pending[q] -= 1
                if not pending[q]:
                    queue.append(q)
        if len(self.topological) != len(self.nodes):
            raise ValueError('the parasite graph must be acyclic')
        self.reticulation_vertices = tuple(v for v in self.nodes if indegree[v] > 1)
        self.paths: dict[tuple[str, str], tuple[int, ...]] = {}
        for source in self.hnodes:
            self.paths[source, source] = ()
            queue = deque([source])
            while queue:
                v = queue.popleft()
                for e in self.out[v]:
                    q = self.edges[e][1]
                    if (source, q) not in self.paths:
                        self.paths[source, q] = self.paths[source, v] + (e,)
                        queue.append(q)
        self.domains = {}
        for p in self.nodes:
            lo, hi = self.windows[p]
            states = []
            for e, (u, v) in enumerate(self.edges):
                for t in range(max(lo, self.htime[u] + 1), min(hi, self.htime[v]) + 1):
                    if self.children[p] or (self.tips[p] == v and t == self.htime[v]):
                        states.append(State(e, t))
            self.domains[p] = tuple(states)
        self.domain_sets = {p: frozenset(states) for p, states in self.domains.items()}
        self.factor_entries = 0

    def live(self, edge: int, time: int) -> bool:
        u, v = self.edges[edge]
        return self.htime[u] < time <= self.htime[v]

    def stays(self, parent: int, child: int) -> bool:
        return parent == child or (self.edges[parent][1], self.edges[child][0]) in self.paths

    def losses(self, edge: int, time: int, child: int) -> int | None:
        """Literal source loss formula, including its endpoint case."""
        if time == self.htime[self.edges[edge][1]]:
            path = self.paths.get((self.edges[edge][1], self.edges[child][0]))
            return None if path is None else len(path)
        if edge == child:
            return 0
        path = self.paths.get((self.edges[edge][1], self.edges[child][0]))
        return None if path is None else len(path) + 1

    def route(self, edge: int, time: int, child: int) -> tuple[int, ...] | None:
        if edge == child and time < self.htime[self.edges[edge][1]]:
            return (edge,)
        path = self.paths.get((self.edges[edge][1], self.edges[child][0]))
        return None if path is None else path + (child,)

    def arc_event(self, parent: State, child: State) -> tuple[int, dict] | None:
        if child.time <= parent.time:
            return None
        c, d, s, loss_weight = self.weights
        endpoint = parent.time == self.htime[self.edges[parent.edge][1]]
        if endpoint:
            losses = self.losses(parent.edge, parent.time, child.edge)
            if losses is None:
                return None
            return c + loss_weight * losses, {
                'event': 'codivergence', 'losses': losses,
                'shortest_route': self.route(parent.edge, parent.time, child.edge)}
        if self.stays(parent.edge, child.edge):
            losses = self.losses(parent.edge, parent.time, child.edge)
            assert losses is not None
            return d + loss_weight * losses, {
                'event': 'duplication', 'losses': losses,
                'shortest_route': self.route(parent.edge, parent.time, child.edge)}
        landings = []
        for edge in range(len(self.edges)):
            if self.live(edge, parent.time) and self.stays(edge, child.edge):
                losses = self.losses(edge, parent.time, child.edge)
                if losses is not None:
                    landings.append((d + s + loss_weight * losses, edge, losses))
        if not landings:
            return None
        score, edge, losses = min(landings)
        return score, {'event': 'duplication_and_switch', 'losses': losses,
                       'landing_edge': edge,
                       'shortest_route': self.route(edge, parent.time, child.edge)}

    def local(self, p: str, assignment: dict[str, State]) -> tuple[int, dict] | None:
        """A literal local event factor plus a separately checkable certificate."""
        parent = assignment[p]
        cs = self.children[p]
        if parent not in self.domain_sets[p] or any(assignment[q] not in self.domain_sets[q] for q in cs):
            return None
        if not cs:
            return 0, {'event': 'tip', 'cost': 0}
        if any(assignment[q].time <= parent.time for q in cs):
            return None
        target = self.edges[parent.edge][1]
        endpoint = parent.time == self.htime[target]
        certificate: dict[str, Any] = {}
        missing_losses = 0
        if endpoint:
            if self.endpoint_policy == 'divergence' and len(self.out[target]) < 2:
                return None
            # Match children to distinct first host arcs. Reachability is
            # enough: subsequent paths may meet in the reticulate host.
            edge_owner = {}
            def augment(q, seen):
                for e in self.out[target]:
                    if e in seen or not self.stays(e, assignment[q].edge):
                        continue
                    seen.add(e)
                    if e not in edge_owner or augment(edge_owner[e], seen):
                        edge_owner[e] = q
                        return True
                return False
            if not all(augment(q, set()) for q in cs):
                return None
            first_by_child = {q: e for e, q in edge_owner.items()}
            first = tuple(first_by_child[q] for q in cs)
            missing_losses = len(self.out[target]) - len(cs)
            certificate['distinct_first_edges'] = dict(zip(cs, first))
            certificate['branch_routes'] = {
                q: ([e] if e == assignment[q].edge else
                    [e] + list(self.paths[self.edges[e][1], self.edges[assignment[q].edge][0]])
                    + [assignment[q].edge]) for q, e in zip(cs, first)}
        elif not any(self.stays(parent.edge, assignment[q].edge) for q in cs):
            return None
        arc_scores = {q: self.arc_event(parent, assignment[q]) for q in cs}
        if any(item is None for item in arc_scores.values()):
            return None
        total = self.weights[3] * missing_losses + sum(item[0] for item in arc_scores.values())
        certificate.update({'cost': total, 'endpoint': endpoint,
                            'missing_branch_losses': missing_losses,
                            'children': {q: item[1] for q, item in arc_scores.items()}})
        return total, certificate

    def compile_factors(self) -> list[Factor]:
        factors = []
        self.factor_entries = 0
        for p in self.nodes:
            scope = tuple(sorted({p, *self.children[p]}))
            table = {}
            for values in product(*(range(len(self.domains[v])) for v in scope)):
                self.factor_entries += 1
                assignment = {v: self.domains[v][i] for v, i in zip(scope, values)}
                result = self.local(p, assignment)
                if result is not None:
                    table[values] = result[0]
            factors.append(Factor(scope, table))
        return factors

    def score(self, assignment: dict[str, State]) -> tuple[int, dict] | None:
        if set(assignment) != set(self.nodes):
            return None
        local = {p: self.local(p, assignment) for p in self.nodes}
        if any(r is None for r in local.values()):
            return None
        return sum(r[0] for r in local.values()), {p: r[1] for p, r in local.items()}


def choose_order(instance: Instance, factors: list[Factor], strategy='min_fill') -> list[str]:
    if strategy == 'reticulations_last':
        retics = set(instance.reticulation_vertices)
        return [v for v in reversed(instance.topological) if v not in retics] + sorted(retics)
    if strategy != 'min_fill':
        raise ValueError('unknown order strategy')
    adj = {v: set() for v in instance.nodes}
    for f in factors:
        for v in f.scope:
            adj[v].update(set(f.scope) - {v})
    result = []
    while adj:
        def key(v):
            ns = adj[v]
            fill = sum(b not in adj[a] for a, b in permutations(ns, 2)) // 2
            states = 1
            for x in ns | {v}:
                states *= len(instance.domains[x])
            return fill, states, len(ns), v
        v = min(adj, key=key)
        ns = adj.pop(v)
        for x in ns:
            adj[x].discard(v)
            adj[x].update(ns - {x})
        result.append(v)
    return result


def solve(instance: Instance, order: list[str] | None = None,
          strategy='min_fill') -> dict[str, Any]:
    if any(not domain for domain in instance.domains.values()):
        return {'feasible': False, 'cost': None,
                'stats': {'order': list(order or []), 'max_bucket_variables': 0,
                          'induced_width': 0, 'factor_entries_examined': 0,
                          'elimination_entries_examined': 0,
                          'domain_sizes': {v: len(d) for v, d in instance.domains.items()}},
                'infeasible_reason': 'empty vertex state domain'}
    factors = instance.compile_factors()
    if order is None:
        order = choose_order(instance, factors, strategy)
    if len(order) != len(instance.nodes) or set(order) != set(instance.nodes):
        raise ValueError('elimination order must contain every parasite vertex exactly once')
    records = []
    peak_bucket = 0
    evaluated = 0
    for v in order:
        bucket = [f for f in factors if v in f.scope]
        factors = [f for f in factors if v not in f.scope]
        union = set().union(*(set(f.scope) for f in bucket)) | {v}
        remaining = tuple(sorted(union - {v}))
        peak_bucket = max(peak_bucket, len(union))
        table, witnesses = {}, {}
        for tail in product(*(range(len(instance.domains[x])) for x in remaining)):
            assignment = dict(zip(remaining, tail))
            candidates = []
            for state in range(len(instance.domains[v])):
                evaluated += 1
                assignment[v] = state
                costs = [f.value(assignment) for f in bucket]
                if all(cost is not None for cost in costs):
                    candidates.append((sum(costs), state))
            if candidates:
                table[tail], witnesses[tail] = min(candidates)
        factors.append(Factor(remaining, table))
        records.append((v, remaining, witnesses))
    constants = [f.table.get(()) for f in factors]
    stats = {'order': order, 'max_bucket_variables': peak_bucket,
             'induced_width': max(0, peak_bucket - 1),
             'factor_entries_examined': instance.factor_entries,
             'elimination_entries_examined': evaluated,
             'domain_sizes': {v: len(d) for v, d in instance.domains.items()}}
    if any(c is None for c in constants):
        return {'feasible': False, 'cost': None, 'stats': stats}
    assignment = {}
    for v, scope, choices in reversed(records):
        key = tuple(assignment[x] for x in scope)
        assignment[v] = choices[key]
    states = {v: instance.domains[v][i] for v, i in assignment.items()}
    check = instance.score(states)
    optimum = sum(constants)
    assert check is not None and check[0] == optimum
    return {'feasible': True, 'cost': optimum,
            'association': {v: {'edge': states[v].edge,
                                 'host_arc': instance.edges[states[v].edge],
                                 'time': states[v].time} for v in instance.nodes},
            'event_certificate': check[1], 'stats': stats,
            'scoring_convention': '2009 separate shortest-distance score and fork admissibility'}


def brute_force(instance: Instance) -> dict[str, Any]:
    """Independent global enumeration for small verification cases only."""
    best = None
    for values in product(*(instance.domains[v] for v in instance.nodes)):
        result = instance.score(dict(zip(instance.nodes, values)))
        if result is not None and (best is None or result[0] < best):
            best = result[0]
    return {'feasible': best is not None, 'cost': best}


def improve_host_dates(data: dict[str, Any], steps: int) -> dict[str, Any]:
    """Best-improvement adjacent host-date swaps, with exact network scoring.

    All tips retain their dates. A candidate is accepted only when every host
    arc still increases and any supplied host_windows contain the new dates.
    This finite local search is a heuristic; its per-order scores are exact.
    """
    data = json.loads(json.dumps(data))
    cache = {}
    history = []
    def evaluate(d):
        key = tuple(sorted(d['host_times'].items()))
        if key not in cache:
            cache[key] = solve(Instance(d))
        return cache[key]
    current = evaluate(data)
    def score(result):
        return result['cost'] if result['feasible'] else float('inf')
    for _ in range(steps):
        inst = Instance(data)
        movable = sorted((v for v in inst.hnodes if inst.out[v]), key=lambda v: (inst.htime[v], v))
        candidates = []
        for a, b in zip(movable, movable[1:]):
            candidate = json.loads(json.dumps(data))
            candidate['host_times'][a], candidate['host_times'][b] = inst.htime[b], inst.htime[a]
            try:
                result = evaluate(candidate)
            except ValueError:
                continue
            candidates.append((score(result), a, b, candidate, result))
        if not candidates:
            break
        value, a, b, candidate, result = min(candidates, key=lambda x: x[:3])
        if value >= score(current):
            break
        history.append({'swap': [a, b], 'before': current['cost'], 'after': result['cost']})
        data, current = candidate, result
    return {'host_times': data['host_times'], 'reconstruction': current,
            'strict_improvements': history, 'distinct_timings_scored': len(cache),
            'global_optimality_claimed': False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance', type=Path)
    parser.add_argument('--order', choices=['min_fill', 'reticulations_last'], default='min_fill')
    parser.add_argument('--search', type=int, default=0, help='maximum host-date improvement steps')
    args = parser.parse_args()
    data = json.loads(args.instance.read_text())
    result = improve_host_dates(data, args.search) if args.search else solve(Instance(data), strategy=args.order)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
