#!/usr/bin/env python3
"""Exact core-insertion bounds for weighted quartet inconsistency.

Costs are rational vectors in the order ab|cd, ac|bd, ad|bc for a<b<c<d.
The executable is deliberately independent of a branch-and-bound search policy.
"""
from __future__ import annotations
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import argparse, json


def edge(a, b):
    return tuple(sorted((a, b)))


def insert_leaf(tree, leaf, at):
    """Subdivide one literal graph edge and attach the new leaf."""
    tree = set(tree)
    u, v = at
    z = min(min(e) for e in tree) - 1
    tree.remove(at)
    tree.update((edge(u, z), edge(v, z), edge(leaf, z)))
    return tuple(sorted(tree))


@lru_cache(None)
def trees(labels):
    """All unrooted binary trees, without duplicates, by unique reverse deletion."""
    labels = tuple(labels)
    if len(labels) == 3:
        return (tuple(sorted(edge(a, -1) for a in labels)),)
    return tuple(insert_leaf(t, labels[-1], e)
                 for t in trees(labels[:-1]) for e in t)


def distances(tree):
    adj = {}
    for u, v in tree:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    d = {}
    for a in adj:
        d[a] = {a: 0}
        queue = deque([a])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if v not in d[a]:
                    d[a][v] = d[a][u] + 1
                    queue.append(v)
    return d


def quartet_code(d, q):
    a, b, c, z = q
    vals = (d[a][b] + d[c][z], d[a][c] + d[b][z], d[a][z] + d[b][c])
    return min(range(3), key=vals.__getitem__)


def profile(tree, labels):
    d = distances(tree)
    return {q: quartet_code(d, q) for q in combinations(labels, 4)}


@lru_cache(None)
def _five_templates():
    return tuple(profile(t, tuple(range(5))) for t in trees(tuple(range(5))))


def five_profiles(y):
    # Only the constant universal 15-profile table is cached.
    return tuple({tuple(y[i] for i in q): t for q, t in p.items()} for p in _five_templates())


def normalize(costs):
    minima = {q: min(c) for q, c in costs.items()}
    residual = {q: tuple(x - minima[q] for x in c) for q, c in costs.items()}
    return sum(minima.values(), Fraction()), residual


def message(y, h, topology, residual):
    return min(sum((residual[q][p[q]] for q in combinations(y, 4) if q != h), Fraction())
               for p in five_profiles(y) if p[h] == topology)


class Core4Bounds:
    """O(n^5) initialization, O(n^4) storage, O(n) arithmetic per row update.

    Reading every conditional bound takes O(n^4). No heap or claimed benchmark
    speedup is hidden in this reference implementation.
    """
    def __init__(self, n, costs):
        if n < 4:
            raise ValueError('at least four taxa are required')
        self.n = n
        self.supports = tuple(combinations(range(n), 4))
        self.costs = {q: tuple(Fraction(x) for x in costs.get(q, (0, 0, 0))) for q in self.supports}
        if any(len(c) != 3 for c in self.costs.values()):
            raise ValueError('three costs are required per support')
        self.baseline, self.residual = normalize(self.costs)
        self.star = {h: list(self.residual[h]) for h in self.supports}
        for y in combinations(range(n), 5):
            for h in combinations(y, 4):
                for t in range(3):
                    self.star[h][t] += message(y, h, t, self.residual)

    def conditional(self, h, topology):
        return self.baseline + self.star[tuple(h)][topology]

    def lower_bound(self):
        return self.baseline + max(min(row) for row in self.star.values())

    def excluded(self, budget):
        return [(h, t) for h in self.supports for t in range(3)
                if self.conditional(h, t) > budget]

    def update(self, q, costs):
        q = tuple(q)
        costs = tuple(Fraction(x) for x in costs)
        if q not in self.costs or len(costs) != 3:
            raise ValueError('invalid quartet row')
        old_min, new_min = min(self.costs[q]), min(costs)
        old_res = self.residual[q]
        new_res = tuple(x - new_min for x in costs)
        affected = {q}
        # A changed row K belongs to precisely the quintets K union {x}.
        # Save/recompute only their constant-size messages; no O(n^5) cache.
        for x in range(self.n):
            if x in q:
                continue
            y = tuple(sorted(q + (x,)))
            old = {(h, t): message(y, h, t, self.residual)
                   for h in combinations(y, 4) if h != q for t in range(3)}
            self.residual[q] = new_res
            for (h, t), value in old.items():
                self.star[h][t] += message(y, h, t, self.residual) - value
                affected.add(h)
            self.residual[q] = old_res
        for t in range(3):
            self.star[q][t] += new_res[t] - old_res[t]
        self.residual[q] = new_res
        self.costs[q] = costs
        self.baseline += new_min - old_min
        return affected

    def prune(self, budget):
        """Safe finite-penalty filtering; preserve every tree costing <= budget.

        Normalize the current full objective once. The fixed penalty B+1 is
        greater than the residual budget B, so no accepted tree can use it.
        A full scan finds the next exclusion; this simple implementation does
        not claim the optional O(n log n) priority-queue filtering bound.
        """
        shift, residual = normalize(self.costs)
        budget = Fraction(budget) - shift
        if budget < 0:
            return {'infeasible': True, 'excluded': [], 'baseline_shift': shift}
        working = Core4Bounds(self.n, residual)
        penalty = budget + 1
        removed = set()
        while True:
            candidate = next(((h, t) for h, t in working.excluded(budget) if (h, t) not in removed), None)
            if candidate is None:
                break
            h, t = candidate
            removed.add(candidate)
            row = list(working.costs[h])
            row[t] = max(row[t], penalty)
            working.update(h, row)
        infeasible = working.lower_bound() > budget or any(all((h, t) in removed for t in range(3)) for h in self.supports)
        return {'infeasible': infeasible, 'excluded': sorted(removed), 'baseline_shift': shift}


def simultaneous_insert(core_tree, placements):
    """Construct a literal global tree from independently chosen core edges.

    Each original edge is replaced by a path; the assigned leaves attach at
    separate degree-three path vertices. Suppressing all but one outside leaf
    recovers its chosen core-edge insertion.
    """
    tree = set(core_tree)
    z = min(min(e) for e in tree) - 1
    for e in core_tree:
        labels = sorted(x for x, chosen in placements.items() if chosen == e)
        if not labels:
            continue
        u, v = e
        tree.remove(e)
        prev = u
        for x in labels:
            tree.add(edge(prev, z))
            tree.add(edge(x, z))
            prev = z
            z -= 1
        tree.add(edge(prev, v))
    return tuple(sorted(tree))


def core_optimum(n, core, costs, conditional=None):
    """Exact selected-support optimum plus independent residual baseline.

    Select supports containing at least three core taxa. Enumerate core trees,
    independently optimize each outside leaf's insertion, then construct an
    attaining tree for precisely that selected objective.
    """
    core = tuple(sorted(core))
    if len(core) < 3 or any(x not in range(n) for x in core):
        raise ValueError('core must contain at least three supplied taxa')
    all_q = tuple(combinations(range(n), 4))
    costs = {q: tuple(Fraction(x) for x in costs.get(q, (0, 0, 0))) for q in all_q}
    baseline, residual = normalize(costs)
    outside = [x for x in range(n) if x not in core]
    best = None
    for tree in trees(core):
        p = profile(tree, core)
        if conditional is not None and p.get(tuple(conditional[0])) != conditional[1]:
            continue
        value = sum((residual[q][t] for q, t in p.items()), Fraction())
        placements = {}
        for x in outside:
            candidates = []
            for e in tree:
                inserted = insert_leaf(tree, x, e)
                d = distances(inserted)
                score = sum((residual[q][quartet_code(d, q)] for triple in combinations(core, 3)
                             for q in [tuple(sorted(triple + (x,)))]), Fraction())
                candidates.append((score, e))
            score, e = min(candidates)
            value += score
            placements[x] = e
        if best is None or value < best[0]:
            best = value, simultaneous_insert(tree, placements)
    if best is None:
        raise ValueError('conditional topology has no core realization')
    return baseline + best[0], best[1]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('input', help='JSON: {n, costs: [{taxa:[a,b,c,d], costs:[x,y,z]}], budget?}')
    args = ap.parse_args()
    data = json.load(open(args.input))
    costs = {tuple(row['taxa']): tuple(Fraction(x) for x in row['costs']) for row in data['costs']}
    solver = Core4Bounds(data['n'], costs)
    out = {'lower_bound': str(solver.lower_bound()), 'independent_minima': str(solver.baseline)}
    if 'budget' in data:
        filtered = solver.prune(Fraction(data['budget']))
        filtered['baseline_shift'] = str(filtered['baseline_shift'])
        out.update(filtered)
    print(json.dumps(out, indent=2))


if __name__ == '__main__':
    main()
