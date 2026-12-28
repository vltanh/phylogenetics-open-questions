#!/usr/bin/env python3
"""Independent exact finite checks, not a replacement for the general proof.

Enumerate actual state assignments and compute transition counts edge by edge.
Enumerate complete fibers using coordinate-bounded integer knapsack search,
without assuming the paper's fiber classification. Verify the predicted fibers
and graph components for every reported instance.
"""
from __future__ import annotations
from collections import Counter
from itertools import product, combinations_with_replacement
from pathlib import Path
import json


def raw_columns(m):
    out = {}
    for root, hub, *leaves in product(range(2), repeat=m+2):
        state = (root, hub, *leaves)
        counts = Counter([(root, hub)] + [(hub, s) for s in leaves])
        out[state] = tuple(counts[i, j] for i in range(2) for j in range(2))
    return out


def compressed_columns(m):
    ans = {}
    for state, vector in raw_columns(m).items():
        root, hub, *leaves = state
        tag = {(0, 0): 'A', (1, 0): 'B', (0, 1): 'C', (1, 1): 'D'}[root, hub]
        key = (tag, sum(leaves))
        if key in ans:
            assert ans[key] == vector
        ans[key] = vector
    return ans


def fiber(columns, target, degree):
    """All monomials of given degree and transition counts (no theorem used)."""
    items = [(key, v) for key, v in columns.items()
             if all(a <= b for a, b in zip(v, target))]
    items.sort(key=lambda kv: (-kv[1][0], kv[0]))
    ans = set()
    current = []

    def visit(pos, rem, d):
        if d == 0:
            if not any(rem):
                ans.add(tuple(sorted(current)))
            return
        if pos == len(items):
            return
        key, col = items[pos]
        bound = min([d] + [a // b for a, b in zip(rem, col) if b])
        for count in range(bound+1):
            new = tuple(a-count*b for a, b in zip(rem, col))
            if count:
                current.extend([key]*count)
            if d-count == 0 or any(all(v[j] <= new[j] for j in range(4))
                                  for _, v in items[pos+1:]):
                visit(pos+1, new, d-count)
            if count:
                del current[-count:]
    visit(0, target, degree)
    return ans


def components(monoms, degree_bound):
    nodes = sorted(monoms)
    seen = set()
    out = []
    cs = {u: Counter(u) for u in nodes}
    for start in nodes:
        if start in seen:
            continue
        stack, comp = [start], set()
        seen.add(start)
        while stack:
            u = stack.pop()
            comp.add(u)
            for v in nodes:
                if v in seen:
                    continue
                common = sum((cs[u] & cs[v]).values())
                move_degree = len(u)-common
                if move_degree < degree_bound:
                    seen.add(v)
                    stack.append(v)
        out.append(comp)
    return out


def main():
    compressed_cases = raw_cases = assignments = 0
    largest_raw_fiber = 0
    for m in range(1, 13):
        cols = compressed_columns(m)
        assignments += 2**(m+2)
        target_set = set()
        for q in range(1, m+1):
            target = (m*(m+1), 0, 2*m-q+1, q+1)
            actual = fiber(cols, target, m+2)
            right = tuple(sorted([('B', 0)]*(m+1)+[('D', q)]))
            left = {tuple(sorted([('A', 0)]*m+[('D', i), ('D', q-1-i)]))
                    for i in range(q)}
            assert actual == left | {right}, (m, q, actual)
            comps = components(actual, m+2)
            assert {frozenset(c) for c in comps} == {frozenset(left), frozenset([right])}
            target_set.add(target)
            target_set.add(target[::-1])
            compressed_cases += 1
        assert len(target_set) == 2*m
    for m in range(1, 7):
        cols = raw_columns(m)
        rawA = (0, 0, *([0]*m))
        rawB = (1, 0, *([0]*m))
        dvars = [state for state in cols if state[:2] == (1, 1)]
        for q in range(1, m+1):
            target = (m*(m+1), 0, 2*m-q+1, q+1)
            actual = fiber(cols, target, m+2)
            right = {tuple(sorted([rawB]*(m+1)+[state]))
                     for state in dvars if sum(state[2:]) == q}
            left = {tuple(sorted([rawA]*m+[x, y]))
                    for x, y in combinations_with_replacement(dvars, 2)
                    if sum(x[2:])+sum(y[2:]) == q-1}
            assert actual == left | right, (m, q)
            comps = components(actual, m+2)
            assert {frozenset(c) for c in comps} == {frozenset(left), frozenset(right)}
            largest_raw_fiber = max(largest_raw_fiber, len(actual))
            raw_cases += 1
    result = {
        'status': 'passed',
        'compressed_fibers': compressed_cases,
        'compressed_m_range': [1, 12],
        'raw_fibers': raw_cases,
        'raw_m_range': [1, 6],
        'largest_raw_fiber': largest_raw_fiber,
        'actual_state_assignments_checked': assignments,
        'algorithm': 'full nonnegative fiber enumeration from graph-derived transition columns',
        'lean_compilation': 'not run',
        'scope': 'finite supplementary checks; the uniform argument is in paper and uncompiled Lean draft'
    }
    Path(__file__).with_name('results.json').write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
