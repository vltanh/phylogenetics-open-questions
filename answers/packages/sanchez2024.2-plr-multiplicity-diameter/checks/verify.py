#!/usr/bin/env python3
"""Independent finite checks of the attainer and cutoff; not a Lean proof."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product

from diameter import capacities, diameter


@dataclass(frozen=True)
class Tree:
    species: tuple
    event: str
    children: tuple = ()
    gene: tuple | None = None


def leaf(path, index):
    return Tree(path, "E", gene=(path, index))


def nodes(t):
    return [t] + [v for child in t.children for v in nodes(child)]


def genes(t):
    return {v.gene for v in nodes(t) if v.event == "E"}


def prefix(p, q):
    return q[:len(p)] == p


def species_leaves(profile, p=()):
    if type(profile) is int:
        return [(p, profile)]
    return species_leaves(profile[0], p+(0,)) + species_leaves(profile[1], p+(1,))


def valid(t, profile):
    population = {(p, i) for p, n in species_leaves(profile) for i in range(n)}
    actual = [v.gene for v in nodes(t) if v.event == "E"]
    assert len(actual) == len(set(actual)) and set(actual) == population
    species = {p for p, _ in species_leaves(profile)}
    for v in nodes(t):
        assert any(prefix(v.species, p) for p in species)
        if v.event == "E":
            assert v.children == () and v.species == v.gene[0]
            continue
        assert len(v.children) >= 2
        assert all(prefix(v.species, c.species) for c in v.children)
        if v.event == "S":
            assert len(v.children) == 2
            a, b = v.children
            assert ((prefix(v.species+(0,), a.species) and prefix(v.species+(1,), b.species))
                    or (prefix(v.species+(1,), a.species) and prefix(v.species+(0,), b.species)))


def lca(query, target):
    assert query and query <= genes(target)
    for child in target.children:
        if query <= genes(child):
            return lca(query, child)
    return target


def directed(t, u):
    path = label = 0
    for v in nodes(t):
        if v.event == "E":
            continue
        w = lca(genes(v), u)
        common = 0
        for x, y in zip(v.species, w.species):
            if x != y:
                break
            common += 1
        path += len(v.species) + len(w.species) - 2*common
        label += v.event != w.event
    return path, label


def components(t, u):
    a, b = directed(t, u), directed(u, t)
    return a[0]+b[0], a[1]+b[1]


def graft(profile, p=()):
    if type(profile) is int:
        if profile == 0:
            return None
        t = leaf(p, 0)
        for i in range(1, profile):
            t = Tree(p, "D", (t, leaf(p, i)))
        return t
    left, right = graft(profile[0], p+(0,)), graft(profile[1], p+(1,))
    if left is None:
        return right
    if right is None:
        return left
    return Tree(p, "S", (left, right))


def rootify(t):
    return t if t.event == "E" else Tree((), "D", tuple(map(rootify, t.children)))


def fill(shape, values):
    return next(values) if shape is None else [fill(s, values) for s in shape]


def main():
    shapes = [None, [None, None], [None, [None, None]],
              [[None, None], [None, None]], [None, [None, [None, None]]]]
    checked = 0
    for shape in shapes:
        count = str(shape).count("None")
        for multiplicities in product(range(3), repeat=count):
            if not any(multiplicities):
                continue
            profile = fill(shape, iter(multiplicities))
            expected = capacities(profile)
            species = species_leaves(profile)
            vertices = {p[:i] for p, _ in species for i in range(1, len(p)+1)}
            explicit = sum(max(sum(n for q, n in species if prefix(p, q))-1, 0)
                           for p in vertices)
            assert explicit == expected.edge_capacity
            t = graft(profile)
            u = rootify(t)
            valid(t, profile)
            valid(u, profile)
            assert all(not v.children or len(v.children) == 2 for v in nodes(t)+nodes(u))
            path, label = components(t, u)
            assert (path, label) == (2*explicit, 2*(expected.represented_species-1))
            for alpha in [Fraction(1, 2), Fraction(3, 4), Fraction(1)]:
                assert alpha*path+(1-alpha)*label == diameter(profile, alpha, 1-alpha)
            checked += 1
    a1, a2, b1 = leaf((0,), 0), leaf((0,), 1), leaf((1,), 0)
    first = Tree((), "D", (Tree((), "D", (a1, b1)), a2))
    second = Tree((), "S", (Tree((0,), "D", (a1, a2)), b1))
    valid(first, [2, 1]); valid(second, [2, 1])
    assert directed(first, second) == (0, 2)
    assert directed(second, first) == (1, 1)
    assert components(first, second) == (1, 3)
    huge = 10**100
    assert diameter([huge, 1], Fraction(1, 2), Fraction(1, 2)) == huge
    for bad in [True, -1, [], [1], [1, 2, 3], [1, -1]]:
        try:
            capacities(bad)
        except ValueError:
            pass
        else:
            raise AssertionError(f"invalid tree accepted: {bad}")
    print(f"Passed {checked} population/attainer checks, the cutoff witness, and exact large-count evaluation.")


if __name__ == "__main__":
    main()
