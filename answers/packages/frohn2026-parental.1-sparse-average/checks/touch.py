"""Exact checks on insertion histories and descendant sizes by birth index."""

from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))

from binary_depth_one import DiGraph, accepted_insertions, upper_data


def histories(n, steps, choose_last=False):
    arcs = [(i, 2*i+j) for i in range(n-1) for j in (1, 2)]
    if choose_last:
        arcs = [(2*i, 2*i+j) for i in range(n-1) for j in (1, 2)]
    tree = DiGraph.from_arcs(arcs)
    original = set(range(2*n-1))
    desc = {v: tree.reachable(v) for v in original}
    sizes = {v: len(d.intersection(tree.leaves)) for v, d in desc.items()}

    def visit(graph, touched, remaining):
        upper = upper_data(graph, {})[0]
        leaves = upper.intersection(graph.leaves)
        m = len(leaves)
        hybrids = {v for v, ps in enumerate(graph.parents) if len(ps) == 2}
        paths = {v for v in upper if graph.reachable(v).intersection(hybrids)}
        assert paths.intersection(original) <= touched
        assert len(paths) <= len(touched)+2*len(hybrids)
        if remaining == 0 or 2*m < n:
            return
        valid = dict(accepted_insertions(graph))
        direct, hit = Counter(), Counter()
        loss = 0
        for (u, v), candidate in valid.items():
            new = {w for w in original - touched if u in desc[w] or v in desc[w]}
            assert v in new
            direct[v] += 1
            hit.update(new)
            after = upper_data(candidate, {})[0].intersection(tree.leaves)
            assert after <= leaves and len(leaves - after) == sizes[v]
            loss += len(leaves - after)
        for v in original - touched:
            if direct[v]:
                assert hit[v] >= (m-1)*sizes[v]
                assert direct[v]*sizes[v] <= 7*hit[v]
            assert hit[v] <= 10*n*sizes[v]
        assert loss <= 7*sum(hit.values())
        if len(hybrids) < n//8:
            assert n*n <= 16*len(valid)
            for v in original - touched:
                assert n*hit[v] <= 160*len(valid)*sizes[v]
        if remaining > 1:
            sample = list(valid.items())
            for (u, v), candidate in sample[::max(1, len(sample)//11)]:
                new = {w for w in original - touched if u in desc[w] or v in desc[w]}
                visit(candidate, touched | new, remaining-1)
    visit(tree, set(), steps)


def cohorts(n):
    total = F()
    moment, size, prediction = Counter(), Counter(), Counter()

    def walk(graph, living, pop, weight):
        nonlocal total
        if len(pop) == n-1:
            if len(living) < 3:
                return
            total += weight
            for i, j in enumerate(pop, 1):
                moment[i] += weight*(j-1-F(i, 2))**2
                prediction[i] += weight*(1+F(n-1-i, j))
                for v in (2*i-1, 2*i):
                    size[v] += weight*len(graph.reachable(v).intersection(graph.leaves))
            return
        if len(living) < 1 or len(living)+n-1-len(pop) < 3:
            return
        step = weight / (3*len(living))
        x = 2*len(pop)+1
        for v in living:
            rest = living - {v}
            walk(graph, rest, pop, step)
            arcs = graph.arcs() if graph else ()
            new = DiGraph.from_arcs(arcs+((v,x),(v,x+1)))
            walk(new, rest | {x,x+1}, pop+(len(living)+1,), 2*step)
    walk(None, {0}, (), F(1))
    assert total >= F(2, 9)
    for i in range(1, n):
        assert moment[i] <= total*27*i/8
        assert size[2*i-1] == size[2*i] == prediction[i]
        assert prediction[i] <= total*59*n/i


if __name__ == "__main__":
    for n in range(4, 7):
        cohorts(n)
    for chain in (False, True):
        histories(8, 4, chain)
        histories(16, 2, chain)
    print("First-hit charges, path coverage and conditional cohort identities passed.")
