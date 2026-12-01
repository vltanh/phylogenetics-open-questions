#!/usr/bin/env python3
"""Count and lazily enumerate exact NMC balls around an arbitrary reconciliation.

Trees use JSON leaves/ordered pairs. An anchor is a preorder list of cells,
each encoded as [binary_path, "v" or "e"]. The baseline has no root stem.
All anchor-dependent data are indexed by gene POSITION, not subtree value.
"""
from __future__ import annotations

import argparse
import itertools
import json
from collections import Counter, deque
from dataclasses import dataclass

from cell_model import Gene, Species, compatible, convolution, shift


@dataclass(slots=True)
class _EnumerationState:
    """Compiled productive state; traversal follows references, not path keys."""
    position: int
    cell_id: int
    choices: list[tuple[_EnumerationState, _EnumerationState]] | None


def positions(gene):
    nodes, parents, children = [], [], []

    def visit(g, parent):
        i = len(nodes)
        nodes.append(g)
        parents.append(parent)
        children.append(())
        if g.label is None:
            children[i] = (visit(g.left, i), visit(g.right, i))
        return i

    visit(gene, None)
    return nodes, parents, children


def covering_chain(species, gene):
    forced = (gene.label is None and
              (species.lca(gene) == species.lca(gene.left) or
               species.lca(gene) == species.lca(gene.right)))
    return sorted((c for c in species.cells if species.allowed(gene, c)
                   and (c[1] or not forced)), key=cell_level)


def cell_level(cell):
    return 2 * len(cell[0]) + (0 if cell[1] else 1)


def all_ancestor_valid(species, gene, mapping):
    """Independent original global specification, including the root convention."""
    nodes, parents, _ = positions(gene)
    if len(mapping) != len(nodes) or mapping[0] != (species.lca(gene), False):
        return False
    for i, (g, c) in enumerate(zip(nodes, mapping)):
        if c not in species.cells or not species.allowed(g, c):
            return False
        p = parents[i]
        while p is not None:
            if not compatible(mapping[p], c):
                return False
            p = parents[p]
    return True


def canonical_anchor(species, gene):
    nodes, _, _ = positions(gene)
    anchor = []
    for g in nodes:
        p = species.lca(g)
        forced = (g.label is None and
                  (p == species.lca(g.left) or p == species.lca(g.right)))
        anchor.append((p, forced))
    anchor[0] = (species.lca(gene), False)
    anchor = tuple(anchor)
    if not all_ancestor_valid(species, gene, anchor):
        raise ValueError('No valid baseline reconciliation; an ancestral stem is excluded.')
    return anchor


class NMCBall:
    def __init__(self, species, gene, anchor, radius):
        if radius < 0:
            raise ValueError('The radius must be a nonnegative integer.')
        if any(x not in species.leaves for x in gene.leaves()):
            raise ValueError('Every gene leaf must label an extant species.')
        self.species, self.gene, self.anchor = species, gene, tuple(anchor)
        self.nodes, self.parents, self.children = positions(gene)
        if not all_ancestor_valid(species, gene, self.anchor):
            raise ValueError('The anchor must be a valid baseline reconciliation.')
        self.radius = radius
        self.cap = min(radius, len(self.nodes) * len(species.cells))
        self.chains = [covering_chain(species, g) for g in self.nodes]
        self.ranks = [{c: sum(cell_level(d) < cell_level(c) for d in chain)
                       for c in species.cells} for chain in self.chains]
        self.local = [{c: abs(rank[self.anchor[i]] - rank[c])
                       for c in species.cells} for i, rank in enumerate(self.ranks)]
        self.tables = [{} for _ in self.nodes]
        self.states = [{} for _ in self.nodes]
        self._preprocess()
        # Sorting and path-key lookups belong to preprocessing. Each later
        # generator step uses only state references, integer indices, and lists.
        self.root_states = tuple(self.states[0][self.anchor[0], k]
                                 for k in sorted(self.tables[0][self.anchor[0]]))

    def distance(self, mapping):
        return sum(self.local[i][c] for i, c in enumerate(mapping))

    def _preprocess(self):
        s, cap = self.species, self.cap
        for i in reversed(range(len(self.nodes))):
            g, table = self.nodes[i], self.tables[i]
            for cell_id, c in enumerate(s.cells):
                if not s.allowed(g, c):
                    table[c] = Counter()
                    continue
                cost = self.local[i][c]
                if not self.children[i]:
                    table[c] = Counter({cost: 1}) if cost <= cap else Counter()
                    if cost <= cap:
                        self.states[i][c, cost] = _EnumerationState(i, cell_id, None)
                    continue
                left, right = self.children[i]
                lh, rh = Counter(), Counter()
                for d, _ in s.transitions[c]:
                    lh.update(self.tables[left][d])
                    rh.update(self.tables[right][d])
                table[c] = shift(convolution(lh, rh, cap), cost, cap)
                for k, count in table[c].items():
                    if count > 0:
                        self.states[i][c, k] = _EnumerationState(i, cell_id, [])
                # Store only productive choices; do not construct complete maps.
                for d, _ in s.transitions[c]:
                    for e, _ in s.transitions[c]:
                        for p, np in self.tables[left][d].items():
                            for q, nq in self.tables[right][e].items():
                                k = cost + p + q
                                if np > 0 and nq > 0 and k <= cap:
                                    self.states[i][c, k].choices.append(
                                        (self.states[left][d, p], self.states[right][e, q]))

    @property
    def histogram(self):
        return dict(sorted(self.tables[0][self.anchor[0]].items()))

    @property
    def count(self):
        return sum(self.histogram.values())

    def mappings(self):
        """Stream maps in productive grammar order using one mutable assignment."""
        current = [0] * len(self.nodes)

        def emit(state):
            current[state.position] = state.cell_id
            if state.choices is None:
                yield None
                return
            for left, right in state.choices:
                for _ in emit(left):
                    for _ in emit(right):
                        yield None

        for state in self.root_states:
            for _ in emit(state):
                yield tuple(self.species.cells[cell_id] for cell_id in current)


def brute_maps(species, gene):
    """Small-check oracle: enumerate choices and test every strict ancestor pair."""
    nodes, _, _ = positions(gene)
    choices = [[c for c in species.cells if species.allowed(g, c)] for g in nodes]
    choices[0] = [(species.lca(gene), False)]
    return [a for a in itertools.product(*choices)
            if all_ancestor_valid(species, gene, a)]


def actual_nmc_graph(species, gene, maps):
    """Consecutive original A(u)-chain replacement, retaining valid maps only."""
    nodes, _, _ = positions(gene)
    chains = [covering_chain(species, g) for g in nodes]
    graph = {a: [] for a in maps}
    permitted = set(maps)
    for a in maps:
        for i, g in enumerate(nodes):
            if i == 0 or g.label is not None:
                continue
            chain = chains[i]
            j = chain.index(a[i])
            for h in (j - 1, j + 1):
                if 0 <= h < len(chain):
                    b = a[:i] + (chain[h],) + a[i + 1:]
                    if b in permitted:
                        graph[a].append(b)
    return graph


def graph_distances(graph, anchor):
    out, pending = {anchor: 0}, deque([anchor])
    while pending:
        a = pending.popleft()
        for b in graph[a]:
            if b not in out:
                out[b] = out[a] + 1
                pending.append(b)
    return out


def encode_cell(c):
    return [''.join('1' if x else '0' for x in c[0]), 'e' if c[1] else 'v']


def decode_cell(c):
    if (not isinstance(c, list) or len(c) != 2 or not isinstance(c[0], str)
            or any(x not in '01' for x in c[0]) or c[1] not in ('v', 'e')):
        raise ValueError('Each cell must be [binary_path, "v" or "e"].')
    return tuple(x == '1' for x in c[0]), c[1] == 'e'


def self_test():
    examples = [
        (['A', 'B'], ['A', 'B']),
        ([[['A', 'B'], 'C'], 'D'], [[['A', 'A'], 'B'], 'D']),
        ([[[['A', 'B'], 'C'], 'D'], 'E'], [[[['A', 'A'], 'B'], 'D'], 'E']),
        ([[['A', 'B'], 'C'], 'D'], [[['A', 'A'], ['A', 'A']], 'D']),
    ]
    anchors = radii = compared = 0
    unequal_equal_subtree_anchor = False
    sizes = []
    for sv, gv in examples:
        s, g = Species(sv), Gene.parse(gv)
        maps = brute_maps(s, g)
        sizes.append(len(maps))
        assert maps
        graph = actual_nmc_graph(s, g, maps)
        nodes, _, _ = positions(g)
        for anchor in maps:
            anchors += 1
            full = NMCBall(s, g, anchor, len(nodes) * len(s.cells))
            bfs = graph_distances(graph, anchor)
            assert len(bfs) == len(maps)
            assert all(full.distance(a) == bfs[a] for a in maps)
            assert full.histogram == dict(sorted(Counter(bfs.values()).items()))
            for i, gi in enumerate(nodes):
                for j in range(i):
                    if gi == nodes[j] and anchor[i] != anchor[j]:
                        unequal_equal_subtree_anchor = True
            # Includes zero, a proper neighborhood, and a radius beyond the diameter.
            for radius in sorted({0, 1, max(bfs.values()), 10**30}):
                ball = NMCBall(s, g, anchor, radius)
                emitted = list(ball.mappings())
                expected = {a for a in maps if bfs[a] <= radius}
                assert len(emitted) == len(set(emitted))
                assert set(emitted) == expected
                assert ball.count == len(expected)
                assert ball.histogram == dict(sorted(Counter(
                    bfs[a] for a in expected).items()))
                radii += 1
                compared += len(expected)
    assert sizes[2] == 16
    assert unequal_equal_subtree_anchor
    print(json.dumps({'instances': len(examples), 'space_sizes': sizes,
                      'anchors_checked': anchors, 'ball_checks': radii,
                      'maps_compared': compared, 'position_identity_check': True,
                      'status': 'passed'}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--species', help='Species tree JSON')
    parser.add_argument('--gene', help='Gene tree JSON')
    parser.add_argument('--anchor', help='Preorder cells JSON; default is the minimal map')
    parser.add_argument('--radius', type=int, default=0)
    parser.add_argument('--enumerate', action='store_true', help='Stream maps as JSON lines')
    parser.add_argument('--self-test', action='store_true')
    args = parser.parse_args()
    if args.self_test:
        self_test()
        return
    if args.species is None or args.gene is None:
        parser.error('--species and --gene are required')
    s, g = Species(json.loads(args.species)), Gene.parse(json.loads(args.gene))
    anchor = (tuple(decode_cell(c) for c in json.loads(args.anchor))
              if args.anchor else canonical_anchor(s, g))
    ball = NMCBall(s, g, anchor, args.radius)
    print(json.dumps({'anchor': [encode_cell(c) for c in anchor],
                      'radius': args.radius, 'counts': ball.histogram,
                      'total': ball.count}))
    if args.enumerate:
        for mapping in ball.mappings():
            print(json.dumps([encode_cell(c) for c in mapping]))


if __name__ == '__main__':
    main()
