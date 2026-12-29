"""Full forest enumeration under Kingman's coalescent on the selected edges."""

from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import comb, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from quartets import Parent, QuartetOracle


def level_two(survival=F(1, 2)):
    def parent(v, gamma=F(1)):
        return Parent(v, survival, gamma)

    parents = ((), (parent(0),), (parent(0),), (parent(1),), (parent(1),),
               (parent(2),), (parent(2),), (parent(3, F(1, 4)), parent(5, F(3, 4))),
               (parent(3),), (parent(4, F(2, 5)), parent(6, F(3, 5))), (parent(4),),
               (parent(5),), (parent(6),), (parent(7),), (parent(9),))
    return parents, (8, 10, 11, 12, 13, 14)


def branched():
    p, tips = level_two()
    return p + ((Parent(13, F(1, 2)),),) * 2, tips[:4] + (15, 16, 14)


@cache
def order_mass(k, j, z):
    """Mass of one specified ordered sequence of mergers from k to j components."""
    rates = [comb(r, 2) for r in range(j, k + 1)]
    return sum(z**a / prod(b-a for b in rates if b != a) for a in rates)


@cache
def edge(trees, z):
    """Enumerate every possible rooted output forest, with all coalescences."""
    mass = defaultdict(F)

    def descend(group):
        k, j = len(trees), len(group)
        w = order_mass(k, j, z)
        assert w >= 0
        if w:
            mass[group] += w
        for i, r in combinations(range(j), 2):
            joined = (group[i], group[r])
            smaller = group[:i] + group[i+1:r] + group[r+1:] + (joined,)
            descend(smaller)

    descend(trees)
    assert sum(mass.values()) == 1
    return tuple(mass.items())


def complete(parents, tips, common):
    """Process every species vertex through the root, even after previous mergers."""
    root_edge = (Parent(-1, F(0)),)
    law = {tuple(zip(tips, range(len(tips)), strict=True)): F(1)}
    for v in reversed(range(len(parents))):
        arcs = parents[v] if v else root_edge
        after = defaultdict(F)
        for frontier, weight in law.items():
            here = tuple(t for x, t in frontier if x == v)
            if not here:
                after[frontier] += weight
                continue
            away = tuple(entry for entry in frontier if entry[0] != v)
            blocks = 1 if common else len(here)
            for allocated in product(arcs, repeat=blocks):
                factor = prod(e.inheritance for e in allocated)
                if not factor:
                    continue
                listing = allocated * len(here) if common else allocated
                pieces = []
                for parent in arcs:
                    group = tuple(t for t, e in zip(here, listing, strict=True) if e is parent)
                    terms = [(tuple((parent.vertex, t) for t in out), p)
                             for out, p in edge(group, parent.survival)]
                    pieces.append(terms)
                for combination in product(*pieces):
                    state = away + tuple(t for out, _ in combination for t in out)
                    after[state] += weight * factor * prod(p for _, p in combination)
        law = dict(after)
        assert sum(law.values()) == 1
    trees = defaultdict(F)
    for frontier, weight in law.items():
        ((v, tree),) = frontier
        assert v == -1
        trees[tree] += weight
    return dict(trees)


def clades(tree):
    if isinstance(tree, int):
        return {frozenset((tree,))}
    groups = clades(tree[0]) | clades(tree[1])
    groups.add(frozenset().union(*groups))
    return groups


def split(tree, row):
    matches = set()
    for group in clades(tree):
        selected = tuple(v in group for v in row)
        if sum(selected) == 2:
            matches.add(next(i for i in range(3) if selected[i+1] == selected[0]))
    assert len(matches) == 1
    return matches.pop()


def project(law, row):
    out = [F(0)] * 3
    for tree, weight in law.items():
        out[split(tree, row)] += weight
    return tuple(out)


def assignment_rows():
    for name, data in (("single", level_two()), ("paired", branched())):
        parents, tips = data
        variants = []
        for common in (False, True):
            computed = QuartetOracle(parents, common=common).table(tips)
            for q in computed:
                law = complete(parents, tuple(tips[i] for i in q), common)
                exact = project(law, range(4))
                assert exact == computed[q]
                yield name, int(common), *(i + 1 for i in q), *exact
            variants.append(computed)
        assert (variants[0] == variants[1]) == (name == "single")


def reference():
    return "".join("\t".join(map(str, row)) + "\n" for row in assignment_rows())


def check():
    assert reference() == Path(__file__).with_name("reference.tsv").read_text()
    parents, tips = branched()
    for common in (False, True):
        five = (tips[0], tips[2], tips[4], tips[5], tips[6])
        expected = QuartetOracle(parents, common=common).table(five)
        shared = complete(parents, five, common)
        assert {row: project(shared, row) for row in expected} == expected
        slots = (tips[6], tips[6], tips[6], tips[5])
        assert project(complete(parents, slots, common), range(4)) == (
            QuartetOracle(parents, common=common).cf(slots))


if __name__ == "__main__":
    check()
    print("Coalescent forest and shared-locus projections agree with the quartet evaluator.")
