#!/usr/bin/env python3
"""Exhaustive small-map checks and independent updates for the streaming code."""
from itertools import product
import json
from pathlib import Path
from enumerate import Enumerator, decode


def ancestor_by_parent_walk(species, ancestor, descendant):
    """Oracle independent of the executable's preorder-interval predicate."""
    here = descendant
    while here is not None:
        if here == ancestor:
            return True
        here = species.parent[here]
    return False


def literal_duplication(e, vertex, mapping):
    """Literal D-i/D-ii: equal image, or a shared edge of the two paths.

    This does not call Enumerator.duplication, Tree.ancestor, or Tree.lca.
    Validity is checked separately; a child path must reach the parent image.
    """
    children = e.g.children[vertex]
    if not children:
        return False
    top = mapping[vertex]
    left, right = (mapping[x] for x in children)
    if top == left or top == right:
        return True  # D-i

    def path_edges(bottom):
        edges = set()
        here = bottom
        while here != top:
            parent = e.s.parent[here]
            assert parent is not None, "oracle received a non-ancestral map"
            edges.add((parent, here))
            here = parent
        return edges

    return bool(path_edges(left) & path_edges(right))  # D-ii


def literal_cost(e, mapping):
    return sum(e.weights[v] * literal_duplication(e, v, mapping) for v in e.g.internal)


def independent_maps(e):
    """All complete maps, using parent-walk validity and literal event costs."""
    for values in product(range(e.s.n), repeat=len(e.g.internal)):
        mapping = list(e.minimum_map)
        for v, value in zip(e.g.internal, values):
            mapping[v] = value
        if all(ancestor_by_parent_walk(e.s, mapping[p], mapping[v])
               for v, p in enumerate(e.g.parent) if p is not None):
            cost = literal_cost(e, mapping)
            if cost <= e.bound:
                yield tuple(mapping), cost


class Audited(Enumerator):
    def check_state(self):
        g,s = self.g,self.s
        assert all(s.ancestor(self.f[p],self.f[v]) for v,p in enumerate(g.parent) if p is not None)
        oracle = [literal_duplication(self, v, self.f) for v in range(g.n)]
        assert self.dup == oracle == [self.duplication(v) for v in range(g.n)]
        assert self.cost == literal_cost(self, self.f)
        for v in range(g.n):
            k = self.key(v)
            assert self.index.data[self.index.size+v] == k
            if k is not None:
                f = self.f.copy()
                f[v] = s.parent[f[v]]
                c = literal_cost(self, f)
                assert c-self.cost == k >= 0

    def apply(self,v):
        before = [self.key(x) for x in range(self.g.n)]
        old = super().apply(v)
        after = [self.key(x) for x in range(self.g.n)]
        assert {i for i,(a,b) in enumerate(zip(before,after)) if a!=b} <= self.affected(v)
        self.check_state()
        return old

    def undo(self,old):
        before = [self.key(x) for x in range(self.g.n)]
        super().undo(old)
        after = [self.key(x) for x in range(self.g.n)]
        assert {i for i,(a,b) in enumerate(zip(before,after)) if a!=b} <= self.affected(old[0])
        self.check_state()


def shapes(n):
    if n == 1:
        yield None
    else:
        for k in range(1,n):
            for a in shapes(k):
                for b in shapes(n-k):
                    yield [a,b]


def label_shape(shape,labels):
    labels = iter(labels)
    def go(t):
        return next(labels) if t is None else [go(t[0]),go(t[1])]
    return go(shape)


def main():
    cases = outputs = 0
    species_cases = ["A",["A","B"],[["A","B"],"C"],["A",["B","C"]],
                     [["A","B"],["C","D"]]]
    for species in species_cases:
        labels = []
        def collect(t):
            if isinstance(t,str): labels.append(t)
            else:
                for a in t: collect(a)
        collect(species)
        for leaves in range(1,5):
            for shape in shapes(leaves):
                # All assignments for <=3 species, a representative sample for 4.
                assignments = product(labels,repeat=leaves)
                if len(labels)==4:
                    assignments = [tuple(labels[i%4] for i in range(leaves)),tuple("A" for _ in range(leaves))]
                for assignment in assignments:
                    gene = label_shape(shape,assignment)
                    count = 2*leaves-1
                    weight_options = [[1]*count,[i%3 for i in range(count)]]
                    for weights in weight_options:
                        for extra in (0,1,2,3):
                            e=Audited(species,gene,extra,weights)
                            e.check_state()
                            expected=dict(independent_maps(e))
                            records=list(e.records())
                            got=decode(records)
                            assert len(got)==len(set(got))
                            assert set(got)==set(expected)
                            assert all(r['cost']==expected[f] for r,f in zip(records,got))
                            assert e.cost==e.minimum_cost and tuple(e.f)==e.minimum_map
                            N=len(records)
                            assert e.index.queries==2*N-1
                            assert e.descents==e.ascents==N-1
                            assert e.index.refreshes <=10*(N-1)
                            height=max(e.s.depth)
                            assert e.maximum_stack <=1+len(e.g.internal)*height
                            cases+=1; outputs+=N
    # The original paper's equal-tree example: the first step costs TWO under
    # its own D-i/D-ii rule; do not use the prose Gamma_1 example as an oracle.
    e=Enumerator([["A","B"],"C"],[["A","B"],"C"],1)
    assert len(list(e.records()))==1
    e=Enumerator([["A","B"],"C"],[["A","B"],"C"],2)
    assert len(list(e.records()))==2
    result={"cases":cases,"outputs_compared":outputs,"status":"passed",
            "checks":["global validity","literal D-i/D-ii parent-walk oracle",
                      "all Cartesian-product maps",
                      "no duplicate outputs","weighted and zero costs","local key repair",
                      "forward and undo invariants","exact successor-query count",
                      "ten refreshes per nonroot output","stack-depth bound"]}
    Path(__file__).with_name("verification.json").write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps(result,indent=2))


if __name__=="__main__":
    main()
