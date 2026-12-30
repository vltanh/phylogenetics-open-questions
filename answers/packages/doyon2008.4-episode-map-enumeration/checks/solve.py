#!/usr/bin/env python3
"""Exact interval-ME location enumeration; standard-library implementation.

The min-episode greedy subroutine is due to Czabarka--Szekely--Vision
(arXiv:1209.5699, discrete model). Prefix normalization and enumeration
are the extension studied in this package. Arithmetic-operation bounds
refer to this simple implementation, not the faster published optimizer.
"""
from __future__ import annotations
import argparse
import json
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True)
class Instance:
    species_parent: tuple[int, ...]
    gene_parent: tuple[int, ...]
    lower: tuple[int, ...]
    upper: tuple[int, ...]

    @classmethod
    def from_dict(cls, data):
        inst = cls(*(tuple(data[k]) for k in
                     ('species_parent', 'gene_parent', 'lower', 'upper')))
        inst.validate()
        return inst

    def validate(self):
        n, m = len(self.species_parent), len(self.gene_parent)
        if n == 0 or self.species_parent[0] != -1:
            raise ValueError('Species tree must have root 0 and be nonempty.')
        if any(not 0 <= p < i for i, p in enumerate(self.species_parent) if i):
            raise ValueError('Species parents must precede their children.')
        if any(not -1 <= p < i for i, p in enumerate(self.gene_parent)):
            raise ValueError('Gene-forest parents must precede their children.')
        if len(self.lower) != m or len(self.upper) != m:
            raise ValueError('Every duplication needs lower and upper endpoints.')
        for lo, hi in zip(self.lower, self.upper):
            if not 0 <= lo < n or not 0 <= hi < n or not below(self.species_parent, lo, hi):
                raise ValueError('An allowed domain must be a nonempty vertical interval.')


def below(parent, a, b):
    """a is b or a descendant of b."""
    while a >= 0:
        if a == b:
            return True
        a = parent[a]
    return False


def ancestors(parent, a):
    while a >= 0:
        yield a
        a = parent[a]


def lca(parent, a, b):
    aa = set(ancestors(parent, a))
    return next(x for x in ancestors(parent, b) if x in aa)


def domain(inst, d):
    out = []
    for s in ancestors(inst.species_parent, inst.lower[d]):
        out.append(s)
        if s == inst.upper[d]:
            return tuple(sorted(out))
    raise ValueError('Invalid interval')


def normalize(inst, prefix=()):
    """Tighten the intervals, preserving every weakly order-preserving map.

    A prefix assigns duplication indices 0,...,len(prefix)-1. Return None
    exactly when no monotone map satisfies those assignments. The forest
    parents encode the ancestor order between fixed duplication vertices.
    """
    if len(prefix) > len(inst.gene_parent):
        raise ValueError('Prefix is too long')
    lo, hi = list(inst.lower), list(inst.upper)
    for d, s in enumerate(prefix):
        if s not in domain(inst, d):
            return None
        lo[d] = hi[d] = s
    for d in reversed(range(len(lo))):
        p = inst.gene_parent[d]
        if p >= 0:
            lo[p] = lca(inst.species_parent, lo[p], lo[d])
    for d, p in enumerate(inst.gene_parent):
        if p >= 0:
            if below(inst.species_parent, hi[d], hi[p]):
                pass
            elif below(inst.species_parent, hi[p], hi[d]):
                hi[d] = hi[p]
            else:
                return None
        if not below(inst.species_parent, lo[d], hi[d]):
            return None
    return Instance(inst.species_parent, inst.gene_parent, tuple(lo), tuple(hi))


def episode_cost(inst, mapping):
    """Sum over species of longest same-location ancestor chains."""
    n, m = len(inst.species_parent), len(inst.gene_parent)
    h = [0] * m
    by_site = [0] * n
    for d in reversed(range(m)):
        h[d] += 1
        by_site[mapping[d]] = max(by_site[mapping[d]], h[d])
        p = inst.gene_parent[d]
        if p >= 0 and mapping[p] == mapping[d]:
            h[p] = max(h[p], h[d])
    return sum(by_site)


def valid(inst, mapping, prefix=()):
    return (len(mapping) == len(inst.gene_parent)
            and tuple(mapping[:len(prefix)]) == tuple(prefix)
            and all(mapping[d] in domain(inst, d)
                    and (p < 0 or below(inst.species_parent, mapping[d], mapping[p]))
                    for d, p in enumerate(inst.gene_parent)))


def greedy(inst):
    """Published discrete interval-ME greedy rule for monotone endpoints.

    A straightforward polynomial implementation. Caller normalizes first.
    The returned full location map witnesses the reported score.
    """
    n, m = len(inst.species_parent), len(inst.gene_parent)
    depth = [0] * n
    for s in range(1, n):
        depth[s] = depth[inst.species_parent[s]] + 1
    active = [True] * m
    answer = [-1] * m
    score = 0
    remaining = m
    while remaining:
        p = min((inst.upper[d] for d in range(m) if active[d]),
                key=lambda s: (-depth[s], s))
        height = [0] * m
        for d in reversed(range(m)):
            height[d] += int(active[d])
            q = inst.gene_parent[d]
            if q >= 0:
                height[q] = max(height[q], height[d])
        k = max(height[d] for d in range(m) if active[d] and inst.upper[d] == p)
        removed = [d for d in range(m) if active[d]
                   and below(inst.species_parent, inst.lower[d], p)
                   and below(inst.species_parent, p, inst.upper[d])
                   and height[d] <= k]
        if not removed:
            raise AssertionError('Greedy step made no progress')
        for d in removed:
            active[d] = False
            answer[d] = p
        remaining -= len(removed)
        score += k
    if not valid(inst, answer) or episode_cost(inst, answer) != score:
        raise AssertionError('Greedy witness failed direct validation')
    return score, tuple(answer)


def minimum(inst, prefix=()):
    normalized = normalize(inst, prefix)
    if normalized is None:
        return None
    return greedy(normalized)


def enumerate_maps(inst, budget=None, stats=None):
    """Yield every map of cost at most budget once, in lexicographic order.

    With budget=None enumerate all minimum-episode location maps. Statistics
    count exact optimizer calls so output-delay claims can be checked.
    """
    if stats is None:
        stats = {}
    stats.setdefault('oracle_calls', 0)
    stats['oracle_calls'] += 1
    first = minimum(inst)
    if first is None:
        return
    if budget is None:
        budget = first[0]
    if first[0] > budget:
        return
    m = len(inst.gene_parent)
    prefix = []
    choices = [domain(inst, d) for d in range(m)]
    next_choice = [0] * m
    # Explicit DFS stack: event counts are not limited by Python recursion depth.
    while True:
        d = len(prefix)
        if d == m:
            yield tuple(prefix)
            if d == 0:
                return
            prefix.pop()
            continue
        if next_choice[d] == len(choices[d]):
            next_choice[d] = 0
            if d == 0:
                return
            prefix.pop()
            continue
        s = choices[d][next_choice[d]]
        next_choice[d] += 1
        prefix.append(s)
        stats['oracle_calls'] += 1
        result = minimum(inst, tuple(prefix))
        if result is None or result[0] > budget:
            prefix.pop()
        elif d + 1 < m:
            next_choice[d + 1] = 0


def supports(inst, budget=None):
    """Exact possible locations for each duplication over budgeted maps.

    Pin one coordinate in a fresh interval instance and call minimum for
    each candidate location; the output set can have gaps.
    """
    first = minimum(inst)
    if first is None:
        return []
    if budget is None:
        budget = first[0]
    out = []
    for d in range(len(inst.gene_parent)):
        supported = []
        for s in domain(inst, d):
            lo, hi = list(inst.lower), list(inst.upper)
            lo[d] = hi[d] = s
            candidate = Instance(inst.species_parent, inst.gene_parent,
                                 tuple(lo), tuple(hi))
            r = minimum(candidate)
            if r is not None and r[0] <= budget:
                supported.append(s)
        out.append(supported)
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('instance', type=Path)
    parser.add_argument('--budget', type=int)
    parser.add_argument('--limit', type=int, default=100)
    args = parser.parse_args()
    inst = Instance.from_dict(json.loads(args.instance.read_text()))
    best = minimum(inst)
    stats = {}
    output = []
    it = enumerate_maps(inst, args.budget, stats)
    for _, mapping in zip(range(args.limit + 1), it):
        output.append({'map': mapping, 'episodes': episode_cost(inst, mapping)})
    print(json.dumps({'minimum': best, 'supports': supports(inst, args.budget),
                      'maps': output[:args.limit], 'truncated': len(output) > args.limit,
                      'stats': stats}, indent=2))


if __name__ == '__main__':
    main()
