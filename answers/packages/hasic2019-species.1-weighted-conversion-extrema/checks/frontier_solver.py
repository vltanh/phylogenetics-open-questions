#!/usr/bin/env python3
"""Exact all-weight DLC frontier DP, with a literal history and conversion pairs.

Trees are integers (species labels) or nested binary tuples. Species labels
must be distinct; gene labels may repeat or omit species. Weights are converted
to fractions.Fraction. The algorithm is exponential in the observed gene size,
not a large-instance heuristic. It uses the original unrestricted same-cell
duplication/loss pairing convention.

The returned history uses the existing solver.py representation. Its score and
observed topology are checked independently of the DP recurrence. No Lean
refinement or compilation of this Python implementation is claimed.
"""
from __future__ import annotations

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import product
import json
import sys

from solver import inspect_history, value


def leaf(t):
    return isinstance(t, int)


def as_tree(t):
    if leaf(t):
        return t
    if isinstance(t, (list, tuple)) and len(t) == 2:
        return (as_tree(t[0]), as_tree(t[1]))
    raise ValueError('A tree is an integer label or a pair of trees.')


def canonical(t):
    if t is None or leaf(t):
        return t
    return tuple(sorted((canonical(t[0]), canonical(t[1])), key=repr))


@dataclass(frozen=True)
class GeneNode:
    left: int | None
    right: int | None
    labels: frozenset[int]
    tips: int
    label: int | None


class FrontierSolver:
    """A state is (species cell, observed occurrence frontier, extinct entries)."""

    def __init__(self, species, gene, d, loss, conversion, mode='auto'):
        self.species, self.gene = as_tree(species), as_tree(gene)
        self.d, self.loss, self.conversion = map(Fraction, (d, loss, conversion))
        if min(self.d, self.loss, self.conversion) < 0:
            raise ValueError('Event costs must be nonnegative.')
        if mode not in ('auto', 'general', 'lca_extension'):
            raise ValueError('Mode must be auto, general, or lca_extension.')
        self.mode = ('lca_extension' if self.conversion >= self.d else 'general') if mode == 'auto' else mode
        if self.mode == 'lca_extension' and self.conversion < self.d:
            raise ValueError('The LCA-extension algorithm requires conversion cost >= duplication cost.')
        self.beta = max(Fraction(0), self.d + self.loss - self.conversion)
        self.species_labels = {}

        def record_species(s):
            if leaf(s):
                labels = frozenset((s,))
            else:
                a, b = record_species(s[0]), record_species(s[1])
                if a & b:
                    raise ValueError('Species labels must be unique.')
                labels = a | b
            self.species_labels[s] = labels
            return labels

        all_species = record_species(self.species)
        self.nodes = []

        def record_gene(g):
            if leaf(g):
                node = GeneNode(None, None, frozenset((g,)), 1, g)
            else:
                a, b = record_gene(g[0]), record_gene(g[1])
                A, B = self.nodes[a], self.nodes[b]
                node = GeneNode(a, b, A.labels | B.labels, A.tips + B.tips, None)
            self.nodes.append(node)
            return len(self.nodes) - 1

        self.root = record_gene(self.gene)
        if not self.nodes[self.root].labels <= all_species:
            raise ValueError('Every observed gene species must occur in the species tree.')
        n = self.nodes[self.root].tips
        self.cap = n if self.mode == 'lca_extension' else 2*n-1
        self.decisions = {}
        self.transitions = 0
        # Each instance owns its cache; successive requests do not retain old solvers.
        self.cuts = lru_cache(None)(self.cuts)
        self.boundaries = lru_cache(None)(self.boundaries)
        self.optimum = lru_cache(None)(self.optimum)

    def cuts(self, g):
        n = self.nodes[g]
        if n.left is None:
            return ((g,),)
        return ((g,),) + tuple(tuple(sorted(a + b))
                              for a in self.cuts(n.left) for b in self.cuts(n.right))

    def boundaries(self, s, F):
        """Precompute legal native refinements independently of k and r."""
        A, B = self.species_labels[s[0]], self.species_labels[s[1]]
        transitions = []
        if self.mode == 'lca_extension':
            def normal_cut(g):
                n = self.nodes[g]
                if n.labels <= A or n.labels <= B:
                    return (g,)
                x, y = self.nodes[n.left].labels, self.nodes[n.right].labels
                if (x <= A and y <= B) or (y <= A and x <= B):
                    return (g,)
                return normal_cut(n.left) + normal_cut(n.right)
            frontiers = (tuple(sorted(sum((normal_cut(g) for g in F), ()))),)
        else:
            frontiers = (tuple(sorted(sum(pieces, ())))
                         for pieces in product(*(self.cuts(g) for g in F)))
        for J in frontiers:
            left, right, records = [], [], []
            extra_left = extra_right = 0
            for g in J:
                n = self.nodes[g]
                if n.labels <= A:
                    left.append(g)
                    extra_right += 1
                    records.append(('left', g))
                elif n.labels <= B:
                    right.append(g)
                    extra_left += 1
                    records.append(('right', g))
                elif n.left is not None:
                    x, y = n.left, n.right
                    if self.nodes[x].labels <= A and self.nodes[y].labels <= B:
                        pass
                    elif self.nodes[y].labels <= A and self.nodes[x].labels <= B:
                        x, y = y, x
                    else:
                        break
                    left.append(x)
                    right.append(y)
                    records.append(('split', g, x, y))
                else:
                    break
            else:
                transitions.append((J, tuple(sorted(left)), tuple(sorted(right)),
                                    extra_left, extra_right, tuple(records)))
        return tuple(transitions)

    def optimum(self, s, F, k):
        if not 0 <= k <= self.cap:
            raise ValueError('State exceeds the proven anonymous-entry cap.')
        if leaf(s):
            q = sum(self.nodes[g].tips - 1 for g in F)
            return self.d*q + self.loss*k - self.beta*min(q, k)
        best = None
        for boundary in self.boundaries(s, F):
            J, L, R, extra_left, extra_right, _ = boundary
            q = len(J) - len(F)
            rmax = self.cap - max(extra_left, extra_right)
            if self.mode == 'lca_extension':
                rmax = min(rmax, k)
            for r in range(rmax + 1):
                if not F and k == 0 and r != 0:
                    continue  # A forest cannot create a lineage from no input.
                self.transitions += 1
                h, t = max(0, r-k), max(0, k-r)
                local = self.d*(q+h) + self.loss*t - self.beta*min(q, t)
                candidate = (local + self.optimum(s[0], L, r+extra_left)
                             + self.optimum(s[1], R, r+extra_right))
                if best is None or candidate < best:
                    best = candidate
                    self.decisions[(s, F, k)] = (boundary, r)
        if best is None:
            raise AssertionError(('No legal frontier transition', s, F, k))
        return best

    def reconstruct(self, s, F, k):
        """Return actual rooted histories keyed by live frontier IDs, plus k extinct roots."""
        if leaf(s):
            def expand(g):
                n = self.nodes[g]
                if n.left is None:
                    assert n.label == s
                    return ('G', s)
                return ('D', expand(n.left), expand(n.right))
            return {g: expand(g) for g in F}, [('L',)] * k

        boundary, r = self.decisions[(s, F, k)]
        J, L, R, extra_left, extra_right, records = boundary
        live_left, extinct_left = self.reconstruct(s[0], L, r+extra_left)
        live_right, extinct_right = self.reconstruct(s[1], R, r+extra_right)
        frontier = {}
        for record in records:
            kind, g = record[:2]
            if kind == 'left':
                frontier[g] = ('S', live_left.pop(g), extinct_right.pop())
            elif kind == 'right':
                frontier[g] = ('S', extinct_left.pop(), live_right.pop(g))
            else:
                frontier[g] = ('S', live_left.pop(record[2]), live_right.pop(record[3]))
        assert not live_left and not live_right
        assert len(extinct_left) == len(extinct_right) == r
        extinct = [('S', a, b) for a, b in zip(extinct_left, extinct_right)]

        def fold(g):
            if g in frontier:
                return frontier[g]
            n = self.nodes[g]
            assert n.left is not None
            return ('D', fold(n.left), fold(n.right))

        live = {g: fold(g) for g in F}
        if r > k:
            extra = extinct[k:]
            extinct = extinct[:k]
            if live:
                anchor = F[0]
                for e in extra:
                    live[anchor] = ('D', live[anchor], e)
            else:
                assert k > 0
                for e in extra:
                    extinct[0] = ('D', extinct[0], e)
        else:
            extinct.extend([('L',)] * (k-r))
        assert len(extinct) == k
        return live, extinct

    def solve(self):
        answer = self.optimum(self.species, (self.root,), 0)
        live, extinct = self.reconstruct(self.species, (self.root,), 0)
        assert not extinct and set(live) == {self.root}
        history = live[self.root]
        project, events = inspect_history(self.species, history)
        assert canonical(project) == canonical(self.gene)
        dups, losses = defaultdict(list), defaultdict(list)
        for ident, s in events['D'].items():
            dups[s].append(ident)
        for ident, s in events['L'].items():
            losses[s].append(ident)
        pairing = tuple((d, l) for s in dups for d, l in zip(dups[s], losses[s])) if self.beta > 0 else ()
        verified = value(self.species, history, pairing, self.d, self.loss, self.conversion)
        assert verified == answer, (verified, answer)
        return dict(value=answer, history=history, pairing=pairing, mode=self.mode,
                    duplications=len(events['D']), losses=len(events['L']),
                    conversions=len(pairing), anonymous_cap=self.cap,
                    states=self.optimum.cache_info().currsize, transitions=self.transitions)


def solve(species, gene, d, loss, conversion, mode='auto'):
    return FrontierSolver(species, gene, d, loss, conversion, mode=mode).solve()


if __name__ == '__main__':
    if len(sys.argv) == 2:
        with open(sys.argv[1]) as stream:
            request = json.load(stream, parse_float=Fraction)
        result = solve(request['species'], request['gene'], *request['weights'])
    else:
        result = solve((0, 1), ((0, 0), (1, 1)), 4, 1, 0)
    result['value'] = str(result['value'])
    print(json.dumps(result, indent=2))
