#!/usr/bin/env python3
"""Exact total-score kernel and consensus-block DP for complete rooted MDC.
The incomplete mode scores induced species subtrees with arbitrary gene copies.

Trees are a leaf string or a two-entry JSON list. The model is rooted binary,
with one species leaf per taxon. The kernel requires single-copy genes.
"""
from __future__ import annotations
import argparse
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path

Tree = str | tuple


def freeze(t):
    if isinstance(t, str):
        return t
    if not isinstance(t, (list, tuple)) or len(t) != 2:
        raise ValueError('Each internal node must have exactly two children')
    a, b = map(freeze, t)
    return canonical(a, b)


def canonical(a, b):
    return (a, b) if repr(a) < repr(b) else (b, a)


@lru_cache(None)
def leaves(t):
    return frozenset([t]) if isinstance(t, str) else leaves(t[0]) | leaves(t[1])


@lru_cache(None)
def clusters(t):
    if isinstance(t, str):
        return frozenset([leaves(t)])
    return clusters(t[0]) | clusters(t[1]) | {leaves(t)}


def validate(t):
    if isinstance(t, str):
        return
    validate(t[0]); validate(t[1])
    if leaves(t[0]) & leaves(t[1]):
        raise ValueError('A taxon occurs more than once in a tree')


def profile(trees):
    ts = tuple(map(freeze, trees))
    if not ts:
        raise ValueError('At least one gene tree is required')
    for t in ts:
        validate(t)
        if leaves(t) != leaves(ts[0]):
            raise ValueError('This kernel requires complete common-taxon gene trees')
    return ts


def proper(t):
    return frozenset(c for c in clusters(t) if 1 < len(c) < len(leaves(t)))


def lineage_count(g, a):
    """Count maximal gene subtrees with all leaf labels in a."""
    a = frozenset(a)
    if leaves(g) <= a:
        return 1
    if isinstance(g, str):
        return 0
    return lineage_count(g[0], a) + lineage_count(g[1], a)


def dc(g, s):
    """Extra-lineage score for complete singly labelled rooted trees."""
    return sum(lineage_count(g, a) - 1 for a in proper(s))


def total(ts, s):
    return sum(dc(t, s) for t in ts)


def consensus(ts):
    c = set(clusters(ts[0]))
    for t in ts[1:]:
        c.intersection_update(clusters(t))
    return frozenset(c)


def children(c, a):
    sub = [b for b in c if b < a]
    return tuple(sorted((b for b in sub if not any(b < d < a for d in sub)), key=lambda x: tuple(sorted(x))))


def shape_on_blocks(g, arms, names):
    """Collapse disjoint clades after restricting to their union."""
    labels = dict(zip(arms, names))
    u = frozenset().union(*arms)
    def rec(t):
        if leaves(t) in labels:
            return labels[leaves(t)]
        if not (leaves(t) & u):
            return None
        if isinstance(t, str):
            raise AssertionError('An arm was not a gene clade')
        a, b = rec(t[0]), rec(t[1])
        if a is None:
            return b
        if b is None:
            return a
        return canonical(a, b)
    result = rec(g)
    if result is None:
        raise AssertionError('Empty local tree')
    return result


def factorize(ts):
    c = consensus(ts)
    fs = []
    for a in sorted(c, key=lambda x: (len(x), tuple(sorted(x)))):
        arms = children(c, a)
        if len(arms) >= 3:
            j = len(fs)
            names = tuple(f'b{j}a{x}' for x in range(len(arms)))
            fs.append({'cluster': a, 'arms': arms, 'names': names,
                       'genes': tuple(shape_on_blocks(t, arms, names) for t in ts)})
    q = max(0, len(leaves(ts[0])) - 2) - sum(1 for a in c if 1 < len(a) < len(leaves(ts[0])))
    assert q == sum(len(f['arms']) - 2 for f in fs)
    return c, fs, q


def graft(parts):
    if not parts:
        raise ValueError('Empty graft')
    s = parts[0]
    for t in parts[1:]:
        s = canonical(s, t)
    return s


def lift(c, fs, local_species):
    by_cluster = {f['cluster']: (f, s) for f, s in zip(fs, local_species)}
    def rec(a):
        if len(a) == 1:
            return next(iter(a))
        arms = children(c, a)
        if len(arms) == 2:
            return canonical(*(rec(x) for x in arms))
        f, s = by_cluster[a]
        sub = {name: rec(arm) for name, arm in zip(f['names'], f['arms'])}
        def subst(t):
            return sub[t] if isinstance(t, str) else canonical(subst(t[0]), subst(t[1]))
        return subst(s)
    return rec(max(c, key=len))


def local_dp(ts):
    """Exact cluster-additive subset DP; one optimal topology and its score."""
    taxa = tuple(sorted(leaves(ts[0])))
    n = len(taxa)
    full = (1 << n) - 1
    sets = {mask: frozenset(taxa[i] for i in range(n) if mask & (1 << i)) for mask in range(1, full + 1)}
    cost = {mask: (0 if mask == full or mask.bit_count() == 1 else sum(lineage_count(t, sets[mask]) - 1 for t in ts)) for mask in sets}
    best, witness, count = {}, {}, {}
    for mask in sorted(sets, key=lambda x: (x.bit_count(), x)):
        if mask.bit_count() == 1:
            best[mask], witness[mask], count[mask] = 0, next(iter(sets[mask])), 1
            continue
        anchor = mask & -mask
        values = []
        left = (mask - 1) & mask
        while left:
            right = mask ^ left
            if right and left & anchor:
                values.append((best[left] + best[right] + cost[mask], canonical(witness[left], witness[right]), count[left] * count[right]))
            left = (left - 1) & mask
        value = min(v[0] for v in values)
        best[mask] = value
        witness[mask] = min((v[1] for v in values if v[0] == value), key=repr)
        count[mask] = sum(v[2] for v in values if v[0] == value)
    return best[full], witness[full], count[full]


def solve(ts):
    c, fs, q = factorize(ts)
    sols = [local_dp(f['genes']) for f in fs]
    s = lift(c, fs, [x[1] for x in sols])
    score = sum(x[0] for x in sols)
    number = 1
    for x in sols:
        number *= x[2]
    assert total(ts, s) == score
    return {'score': score, 'tree': s, 'number_of_optima': number, 'deficit': q,
            'factor_arities': [len(f['arms']) for f in fs]}


def kernel(ts, k):
    if not isinstance(k, int) or k < 0:
        raise ValueError('Budget must be a nonnegative integer')
    c, fs, q = factorize(ts)
    if q > k:
        return {'kind': 'no', 'reason': 'consensus deficit exceeds budget', 'deficit': q}
    if len(ts) > k:
        scores = [(total(ts, s), s) for s in set(ts)]
        value, s = min(scores, key=lambda x: (x[0], repr(x[1])))
        if value <= k:
            return {'kind': 'yes', 'reason': 'an input topology is optimal and feasible', 'tree': s, 'score': value, 'number_of_optima': sum(v == value for v, _ in scores), 'deficit': q}
        return {'kind': 'no', 'reason': 'more genes than budget and no feasible input topology', 'deficit': q}
    if not fs:
        return {'kind': 'yes', 'reason': 'all input topologies coincide', 'tree': ts[0], 'score': 0, 'deficit': q}
    reduced = tuple(graft([f['genes'][i] for f in fs]) for i in range(len(ts)))
    return {'kind': 'kernel', 'budget': k, 'genes': reduced, 'deficit': q,
            'taxa': len(leaves(reduced[0])), 'factor_arities': [len(f['arms']) for f in fs],
            'lift': [{'cluster': sorted(f['cluster']), 'arms': [sorted(a) for a in f['arms']], 'names': f['names']} for f in fs]}


def lift_kernel_solution(ts, reduced_species):
    """Lift a consensus-refining reduced tree and check exact score preservation."""
    c, fs, _ = factorize(ts)
    if not fs:
        return ts[0]
    reduced = tuple(graft([f['genes'][i] for f in fs]) for i in range(len(ts)))
    s = freeze(reduced_species)
    validate(s)
    if leaves(s) != leaves(reduced[0]) or not consensus(reduced) <= clusters(s):
        raise ValueError('A reduced solution must refine the common kernel skeleton')
    locals = [shape_on_blocks(s, tuple(frozenset([name]) for name in f['names']), f['names']) for f in fs]
    answer = lift(c, fs, locals)
    if total(ts, answer) != total(reduced, s):
        raise AssertionError('Kernel lift failed exact score preservation')
    return answer


def anchor_candidates(g, outside, budget):
    """Enumerate clades via mixed nodes below a smallest enclosing gene clade."""
    empty = frozenset()

    @lru_cache(None)
    def marks(t, expansions):
        # Full and empty marks are terminal. Expansions split at an internal node.
        if expansions == 0:
            return {empty, leaves(t)}
        if isinstance(t, str):
            return set()
        result = set()
        for left in range(expansions):
            for a in marks(t[0], left):
                for b in marks(t[1], expansions - 1 - left):
                    result.add(a | b)
        return result

    def visit(t):
        for j in range(min(budget + 1, len(leaves(t)) - 1) + 1):
            yield from marks(t, j)
        if not isinstance(t, str):
            yield from visit(t[0])
            yield from visit(t[1])

    inside = set(visit(g))
    marks.cache_clear()
    for j in range(len(outside) + 1):
        for extra_taxa in combinations(sorted(outside), j):
            for a in inside:
                yield a.union(extra_taxa)


def representative(g):
    """Retain the first copy of each taxon in left-to-right order."""
    seen = set()

    def visit(t):
        if isinstance(t, str):
            if t in seen:
                return None
            seen.add(t)
            return t
        left, right = map(visit, t)
        if left is None:
            return right
        if right is None:
            return left
        return canonical(left, right)

    return visit(g)


def terminal_cost(g):
    """Every observed singleton clade pays its cost in every species tree."""
    return sum(lineage_count(g, {x}) - 1 for x in leaves(g))


def solve_incomplete(trees, k, h=None):
    """Exact induced-subtree MDC optimum and count if the score is at most k.

    Select the h genes observing the most distinct labels. If h is omitted, minimize the exponent in
    the candidate bound. Representatives guide the search. Full gene trees
    give the internal costs, with terminal costs paid in the offset.
    """
    ts = tuple(map(freeze, trees))
    if not ts or type(k) is not int or k < 0:
        raise ValueError("Supply a nonempty profile and a nonnegative integer budget")
    offset = sum(map(terminal_cost, ts))
    k -= offset
    universe = frozenset().union(*(leaves(g) for g in ts))
    order = sorted(ts, key=lambda g: -len(leaves(g)))
    if h is None:
        h = min(range(1, len(ts) + 1),
                key=lambda j: len(universe) - len(leaves(order[j-1])) + 3 * (k // j))
    if type(h) is not int or not 1 <= h <= len(ts):
        raise ValueError("The anchor count must lie between one and the profile size")
    if k < 0:
        return {'kind': 'no'}
    candidates = set()
    for g in order[:h]:
        candidates.update(anchor_candidates(representative(g), universe - leaves(g), k // h))
    candidates.discard(frozenset())
    # Each unordered split is considered once. An optimum is a choice of
    # split together with independent optimal subtrees on its two sides.
    table = {}
    smaller = []
    for x in sorted(candidates, key=lambda y: (len(y), sorted(y))):
        if len(x) == 1:
            table[x] = (0, next(iter(x)), 1)
        else:
            first = min(x)
            for a in smaller:
                if first not in a or not a < x:
                    continue
                b = x - a
                if b not in table:
                    continue
                va, ta, na = table[a]
                vb, tb, nb = table[b]
                cost = va + vb
                if cost > k:
                    continue
                for g in ts:
                    if not leaves(g).isdisjoint(a) and not leaves(g).isdisjoint(b):
                        cost += lineage_count(g, x & leaves(g)) - 1
                if cost > k:
                    continue
                if x not in table or cost < table[x][0]:
                    table[x] = (cost, canonical(ta, tb), na * nb)
                elif cost == table[x][0]:
                    table[x] = (cost, table[x][1], table[x][2] + na * nb)
        if x in table:
            smaller.append(x)
    if universe not in table:
        return {'kind': 'no'}
    score, tree, count = table[universe]
    return {'kind': 'yes', 'tree': tree, 'score': score + offset, 'number_of_optima': count}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('profile', type=Path, help='JSON {"genes": [...], "budget": k optional}')
    mode = p.add_mutually_exclusive_group()
    mode.add_argument('--incomplete', action='store_true', help='Solve induced-subtree MDC up to the budget')
    mode.add_argument('--kernel', action='store_true', help='Return polynomial-time decision kernel instead of optimum')
    a = p.parse_args()
    data = json.loads(a.profile.read_text())
    if a.incomplete:
        result = solve_incomplete(data['genes'], data['budget'], data.get('anchors'))
    else:
        ts = profile(data['genes'])
        result = kernel(ts, data['budget']) if a.kernel else solve(ts)
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
