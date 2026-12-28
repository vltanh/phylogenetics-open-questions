#!/usr/bin/env python3
"""QMC's two-child recursion with a zero-good pair guard at every node.

A caller supplies its ordinary QMC cut routine as ``cut_oracle(taxa, quartets)``.
At an unguarded node that routine receives the unchanged local input and returns
one side of a proper cut (at least two taxa on each side), or None for a star.
No cut routine is needed on path-covering inputs, in particular on every EQS.
This is a literal recursion/reference implementation; decoder.py supplies the
more efficient union-by-size implementation of its all-guarded execution.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass, field
from itertools import combinations
import json
from typing import Callable, Iterable

from decoder import Component, Decoded, Quartet, TreeQueries, cross_pairs

CutOracle = Callable[[tuple[int, ...], tuple[Quartet, ...]], Iterable[int] | None]


class FallbackRequired(RuntimeError):
    """The node has no zero-good pair and needs the caller's QMC cut routine."""


def project_records(quartets: Iterable[Quartet], side: frozenset[int], dummy: int):
    """Original QMC routing: retain 4:0 and 3:1 records; relabel the outgroup.

    2:2 records are decided by the cut and enter neither child. Multiplicities
    and quartet orientation are retained. The dummy must be fresh for this side.
    """
    if dummy in side:
        raise ValueError('the artificial taxon must be outside its child side')
    result = []
    for q in quartets:
        inside = sum(x in side for x in q)
        if inside >= 3:
            result.append(tuple(x if x in side else dummy for x in q))
    return tuple(result)


def zero_good_pair(taxa: tuple[int, ...], quartets: tuple[Quartet, ...], reverse=False):
    """Use only the observed good-edge graph, with no hidden-tree information."""
    separated = {tuple(sorted(pair)) for q in quartets for pair in cross_pairs(q)}
    pairs = combinations(reversed(taxa) if reverse else taxa, 2)
    return next(((a, b) for a, b in pairs if tuple(sorted((a, b))) not in separated), None)


def graft(left: dict[int, set[int]], right: dict[int, set[int]],
          left_dummy: int, right_dummy: int):
    """Remove the two attachment leaves and connect their incident vertices."""
    if left.keys() & right.keys():
        raise ValueError('child vertex identifiers must be disjoint')
    if len(left[left_dummy]) != 1 or len(right[right_dummy]) != 1:
        raise ValueError('attachment taxa must be leaves')
    a = next(iter(left[left_dummy]))
    b = next(iter(right[right_dummy]))
    del left[left_dummy]
    del right[right_dummy]
    left[a].remove(left_dummy)
    right[b].remove(right_dummy)
    left.update(right)
    left[a].add(b)
    left[b].add(a)
    return left


@dataclass
class GuardedResult:
    n: int
    adjacency: dict[int, set[int]]
    guarded_cuts: int
    oracle_calls: int
    routing_record_visits: int
    trace: list[dict] = field(default_factory=list)

    def components(self) -> tuple[Component, ...]:
        """Root the unrooted graph at an internal vertex, without recursive DFS."""
        root = next(v for v, nb in self.adjacency.items() if len(nb) >= 3)
        parent = {root: root}
        order = [root]
        for v in order:
            for u in sorted(self.adjacency[v]):
                if u == parent[v]:
                    continue
                if u in parent:
                    raise ValueError('output graph is not a tree')
                parent[u] = v
                order.append(u)
        if len(order) != len(self.adjacency):
            raise ValueError('output graph is disconnected')
        below = {}
        for v in reversed(order):
            children = [u for u in sorted(self.adjacency[v]) if parent.get(u) == v and u != v]
            if not children:
                if not 0 <= v < self.n:
                    raise ValueError('an artificial taxon survived grafting')
                below[v] = v
            else:
                below[v] = tuple(below[u] for u in children)
        return below[root]

    def newick(self) -> str:
        return Decoded(self.components(), [], 0, 0, False, '').newick()

    def displayed_count(self, quartets: Iterable[Quartet]) -> int:
        query = TreeQueries(self.components(), self.n)
        return sum(query.displays(q) for q in quartets)


def guarded_qmc(n: int, quartets: Iterable[Quartet], *,
                cut_oracle: CutOracle | None = None, reverse_pairs=False,
                keep_trace=False) -> GuardedResult:
    """Run the genuine split/project/recurse/graft QMC framework with the guard.

    The ordinary cut oracle is called only when no zero-good pair exists. Its
    return is used unchanged. The algorithm still recurses on both children,
    inserting two fresh artificial taxa and routing the actual quartet records.
    An explicit task stack avoids recursion-depth restrictions. The reference
    implementation takes O(n^3 + nm) operations on an all-guarded execution;
    decoder.py realizes the proved O(n^2 + m log n) equivalent specialization.
    """
    if not isinstance(n, int) or n < 3:
        raise ValueError('at least three integer-labelled taxa are required')
    records = tuple(tuple(q) for q in quartets)
    for q in records:
        if len(q) != 4 or len(set(q)) != 4 or any(type(x) is not int or not 0 <= x < n for x in q):
            raise ValueError('each record must contain four distinct labels in 0..n-1')
    next_vertex = n
    next_job = 1
    results = {}
    tasks = [('visit', 0, tuple(range(n)), records)]
    trace = []
    guard_count = calls = visits = 0

    def allocate():
        nonlocal next_vertex
        v = next_vertex
        next_vertex += 1
        return v

    def star(taxa):
        center = allocate()
        graph = {center: set(taxa)}
        graph.update((x, {center}) for x in taxa)
        return graph

    while tasks:
        task = tasks.pop()
        if task[0] == 'join':
            _, job, left_job, right_job, dl, dr = task
            results[job] = graft(results.pop(left_job), results.pop(right_job), dl, dr)
            continue
        _, job, taxa, local = task
        if len(taxa) == 3:
            results[job] = star(taxa)
            continue
        pair = zero_good_pair(taxa, local, reverse_pairs)
        if pair is not None:
            side = frozenset(pair)
            guard_count += 1
            mode = 'guard'
        else:
            if cut_oracle is None:
                raise FallbackRequired('no zero-good pair: supply the ordinary QMC cut oracle')
            calls += 1
            selected = cut_oracle(taxa, local)
            if selected is None:
                results[job] = star(taxa)
                if keep_trace:
                    trace.append({'mode': 'oracle-star', 'taxa': list(taxa), 'records': len(local)})
                continue
            side = frozenset(selected)
            mode = 'oracle'
        universe = frozenset(taxa)
        if not side <= universe or not 2 <= len(side) <= len(taxa) - 2:
            raise ValueError('QMC cut oracle must return a side of size 2..s-2, or None')
        other = universe - side
        dl, dr = allocate(), allocate()
        left_q = project_records(local, side, dl)
        right_q = project_records(local, other, dr)
        visits += 2 * len(local)
        left_taxa = tuple(sorted(side | {dl}))
        right_taxa = tuple(sorted(other | {dr}))
        if keep_trace:
            trace.append({'mode': mode, 'taxa': list(taxa), 'left': sorted(side),
                          'right': sorted(other), 'left_dummy': dl, 'right_dummy': dr,
                          'records': len(local), 'left_records': len(left_q),
                          'right_records': len(right_q)})
        left_job, right_job = next_job, next_job + 1
        next_job += 2
        tasks.extend([('join', job, left_job, right_job, dl, dr),
                      ('visit', right_job, right_taxa, right_q),
                      ('visit', left_job, left_taxa, left_q)])
    answer = GuardedResult(n, results.pop(0), guard_count, calls, visits, trace)
    if results:
        raise AssertionError('unconsumed QMC child results')
    leaves = {v for v, nb in answer.adjacency.items() if len(nb) == 1}
    if leaves != set(range(n)):
        raise AssertionError('output leaf set does not match input')
    return answer


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', help='JSON with n and quartets; path-covering inputs need no QMC oracle')
    parser.add_argument('--reverse-pairs', action='store_true')
    args = parser.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    try:
        result = guarded_qmc(data['n'], data['quartets'], reverse_pairs=args.reverse_pairs, keep_trace=True)
    except FallbackRequired as exc:
        print(json.dumps({'status': 'fallback-required', 'reason': str(exc)}, indent=2))
        return
    print(json.dumps({'status': 'completed', 'tree': result.newick(),
                      'guarded_cuts': result.guarded_cuts, 'oracle_calls': result.oracle_calls,
                      'displayed_records': result.displayed_count(data['quartets']),
                      'input_records': len(data['quartets']), 'trace': result.trace}, indent=2))


if __name__ == '__main__':
    main()
