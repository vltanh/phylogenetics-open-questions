#!/usr/bin/env python3
"""Exact cost distributions for the cell-mapping model of Doyon et al. (2009).
Trees are JSON: a leaf is a string, and an internal node is [left, right].
No enumeration of reconciliations is used by the dynamic program.
"""
from __future__ import annotations
import argparse
import itertools
import json
from collections import Counter
from dataclasses import dataclass

@dataclass(frozen=True)
class Gene:
    label: str | None
    left: Gene | None = None
    right: Gene | None = None

    @classmethod
    def parse(cls, value):
        if isinstance(value, str):
            return cls(value)
        if not isinstance(value, list) or len(value) != 2:
            raise ValueError('Each tree is a string leaf or a two-element list.')
        return cls(None, cls.parse(value[0]), cls.parse(value[1]))

    def preorder(self):
        yield self
        if self.label is None:
            yield from self.left.preorder()
            yield from self.right.preorder()

    def leaves(self):
        if self.label is not None:
            return [self.label]
        return self.left.leaves() + self.right.leaves()


def prefix(p, q):
    return q[:len(p)] == p


def compatible(c, d):
    p, edge = c
    q, _ = d
    return prefix(p, q) and (p != q or edge)


class Species:
    def __init__(self, value, stem=False):
        self.vertices = []
        self.leaves = {}
        def visit(v, p):
            self.vertices.append(p)
            if isinstance(v, str):
                if v in self.leaves:
                    raise ValueError('Species labels must be distinct.')
                self.leaves[v] = p
            elif isinstance(v, list) and len(v) == 2:
                visit(v[0], p + (False,))
                visit(v[1], p + (True,))
            else:
                raise ValueError('Invalid binary species tree.')
        visit(value, ())
        self.cells = [(p, False) for p in self.vertices]
        self.cells += [(p, True) for p in self.vertices if p or stem]
        self.transitions = {
            c: [(d, self.losses(c, d)) for d in self.cells if compatible(c, d)]
            for c in self.cells
        }

    def losses(self, c, d):
        p, edge = c
        q, _ = d
        return sum(prefix(p, v) and (p != v or edge) and
                   prefix(v, q) and v != q for v in self.vertices)

    def lca(self, g):
        paths = [self.leaves[x] for x in g.leaves()]
        p = paths[0]
        for q in paths[1:]:
            k = 0
            while k < min(len(p), len(q)) and p[k] == q[k]:
                k += 1
            p = p[:k]
        return p

    def allowed(self, g, c):
        if g.label is not None:
            return c == (self.leaves[g.label], False)
        p = self.lca(g)
        return prefix(c[0], p) if c[1] else c[0] == p


def shift(hist, amount, budget=None):
    return Counter({k + amount: v for k, v in hist.items()
                    if budget is None or k + amount <= budget})


def convolution(a, b, budget=None):
    out = Counter()
    for i, x in a.items():
        for j, y in b.items():
            if budget is None or i + j <= budget:
                out[i + j] += x * y
    return out


def count(species, gene, duplication=1, loss=1, budget=None, root_cell=None):
    if min(duplication, loss) < 0:
        raise ValueError('Event costs must be nonnegative integers.')
    if any(x not in species.leaves for x in gene.leaves()):
        raise ValueError('Every gene leaf must label an extant species.')
    tables = {}
    def build(g):
        if g.label is not None:
            table = {c: Counter({0: 1}) if species.allowed(g, c) else Counter()
                     for c in species.cells}
        else:
            a, b = build(g.left), build(g.right)
            table = {}
            for c in species.cells:
                if not species.allowed(g, c):
                    table[c] = Counter()
                    continue
                left, right = Counter(), Counter()
                for d, distance in species.transitions[c]:
                    left.update(shift(a[d], loss * distance, budget))
                    right.update(shift(b[d], loss * distance, budget))
                table[c] = shift(convolution(left, right, budget),
                                 duplication if c[1] else 0, budget)
        tables[id(g)] = table
        return table
    table = build(gene)
    root_cell = root_cell or (species.lca(gene), False)
    if root_cell not in table:
        raise ValueError('Requested root cell is absent from the species topology.')
    return dict(sorted(table[root_cell].items()))


def count_joint(species, gene, root_cell=None):
    """Recover every (duplications, losses) count by verified radix encoding."""
    internal = sum(g.label is None for g in gene.preorder())
    radix = 2 * internal * len(species.vertices) + 1
    encoded = count(species, gene, duplication=radix, loss=1,
                    root_cell=root_cell)
    return {(k // radix, k % radix): value for k, value in encoded.items()}


def count_weighted_budget(species, gene, duplication, loss, budget, root_cell=None):
    """Use the bounded joint profile; no array indexed by large weighted cost."""
    if min(duplication, loss, budget) < 0:
        raise ValueError('Weights and budget must be nonnegative integers.')
    return sum(value for (d, l), value in count_joint(species, gene, root_cell).items()
               if duplication * d + loss * l <= budget)


def brute_force(species, gene, duplication=1, loss=1, root_cell=None, joint=False):
    """Independent specification: enumerate vertex maps; check ALL ancestors."""
    nodes, parents, children = [], [], []
    def visit(g, parent):
        i = len(nodes)
        nodes.append(g); parents.append(parent); children.append([])
        if g.label is None:
            children[i] = [visit(g.left, i), visit(g.right, i)]
        return i
    visit(gene, None)
    choices = [[c for c in species.cells if species.allowed(g, c)] for g in nodes]
    root_cell = root_cell or (species.lca(gene), False)
    choices[0] = [root_cell] if root_cell in choices[0] else []
    out = Counter()
    for assignment in itertools.product(*choices):
        good = True
        for i in range(len(nodes)):
            p = parents[i]
            while p is not None:
                if not compatible(assignment[p], assignment[i]):
                    good = False
                    break
                p = parents[p]
            if not good:
                break
        if good:
            d = sum(c[1] for c in assignment)
            l = sum(species.losses(assignment[i], assignment[j])
                    for i, js in enumerate(children) for j in js)
            out[(d, l) if joint else duplication * d + loss * l] += 1
    return dict(sorted(out.items()))


def self_test():
    examples = [
        (['A','B'], ['A','B']),
        (['A','B'], [['A','A'],'B']),
        ([['A','B'],'C'], [['A','A'],['B','C']]),
        ([['A','B'],['C','D']], [['A','C'],['B','D']]),
        ([[['A','B'],'C'],'D'], [[['A','A'],'B'],['C','D']]),
        ([['A','B'],['C','D']], [[['A','B'],'A'],['C','D']]),
        ([[[['A','B'],'C'],'D'],'E'], [[[['A','A'],'B'],'D'],'E']),
    ]
    cases = 0
    for s, g in examples:
        species, gene = Species(s), Gene.parse(g)
        for d, l in [(0,1),(1,0),(1,1),(2,3)]:
            expected = brute_force(species,gene,d,l)
            actual = count(species,gene,d,l)
            assert actual == expected, (s,g,d,l,actual,expected)
            for budget in range(8):
                assert count(species,gene,d,l,budget) == {
                    k:v for k,v in expected.items() if k <= budget}
            cases += 1
    # Multiple copies at the root require the optional ancestral stem.
    species, gene = Species(['A','B'], stem=True), Gene.parse([['A','B'],['A','B']])
    root = ((), True)
    assert count(species,gene,root_cell=root) == brute_force(species,gene,root_cell=root)
    # One nontrivial full joint profile, checked by direct event-pair enumeration.
    s, g = examples[-1]
    species, gene = Species(s), Gene.parse(g)
    assert count_joint(species, gene) == brute_force(species, gene, joint=True)
    assert sum(count_joint(species, gene).values()) == 16
    weight, budget = 10**30, 2 * 10**30 + 6
    direct = brute_force(species, gene, weight, 1)
    assert count_weighted_budget(species, gene, weight, 1, budget) == sum(
        value for cost, value in direct.items() if cost <= budget)
    print(json.dumps({'independent_exact_checks':cases+1,
                      'budget_checks':cases*8,'joint_checks':1,
                      'large_weight_budget_checks':1,'status':'passed'}))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--species', help='Species tree JSON')
    p.add_argument('--gene', help='Gene tree JSON')
    p.add_argument('--duplication-cost',type=int,default=1)
    p.add_argument('--loss-cost',type=int,default=1)
    p.add_argument('--budget',type=int)
    p.add_argument('--self-test',action='store_true')
    a=p.parse_args()
    if a.self_test:
        self_test(); return
    if a.species is None or a.gene is None:
        p.error('--species and --gene are required')
    out=count(Species(json.loads(a.species)),Gene.parse(json.loads(a.gene)),
              a.duplication_cost,a.loss_cost,a.budget)
    print(json.dumps({'counts':out,'total':sum(out.values())},indent=2))
if __name__ == '__main__': main()
