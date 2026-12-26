#!/usr/bin/env python3
"""Exact finite checks for the CAMUS budget and quartet mixture."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
import json
from pathlib import Path
import re

ROOT = 14
DONOR_SPLIT = 15
CATERPILLAR = (
    8, 8, 9, 10, 11, 12, 13, 14,
    9, 10, 11, 12, 13, 14, None, None,
)
TWO_GRAFTS = (
    8, 8, 9, 9, 10, 10, 11, 11,
    12, 12, 13, 13, 14, 14, None, None,
)
PLATEAU_QUARTETS = ((0, 3, 1, 2), (1, 7, 2, 5), (1, 7, 5, 6), (2, 4, 3, 5))


def upward(parent, node):
    result = set()
    while node is not None:
        assert node not in result
        result.add(node)
        node = parent[node]
    return result


def induced_split(parent, quartet):
    a, b, c, d = [upward(parent, x) for x in quartet]
    return len(a ^ b) + len(c ^ d) < min(
        len(a ^ c) + len(b ^ d), len(a ^ d) + len(b ^ c)
    )


def possible_additions(parent, quartets):
    base = [induced_split(parent, q) for q in quartets]
    paths = {i: upward(parent, i) for i in range(ROOT + 1)}
    for donor, recipient in product(range(ROOT), repeat=2):
        if recipient in paths[donor]:
            continue
        switched = list(parent)
        switched[donor] = switched[recipient] = DONOR_SPLIT
        switched[DONOR_SPLIT] = parent[donor]
        gains = frozenset(
            i for i, q in enumerate(quartets, start=1)
            if not base[i - 1] and induced_split(switched, q)
        )
        if gains:
            start = donor if donor in paths[recipient] else parent[donor]
            a, b = paths[start], paths[parent[recipient]]
            # In both input trees below every ancestral vertex has a
            # greater index, so the least common ancestor is the minimum.
            cycle = (a ^ b) | {min(a & b)}
            common = min(paths[donor] & paths[recipient])
            expected = {v for v in (paths[parent[donor]] | paths[parent[recipient]])
                        if common in paths[v]}
            assert cycle == expected
            yield (donor, recipient), gains, cycle


def check_plateau():
    addons = list(possible_additions(CATERPILLAR, PLATEAU_QUARTETS))
    assert Counter(tuple(sorted(g)) for _, g, _ in addons) == {
        (1,): 13, (2,): 6, (3,): 14, (4,): 14, (2, 3): 7,
    }
    double = [c for _, g, c in addons if len(g) == 2]
    assert all(set(range(9, 14)) <= c for c in double)
    assert all(len(c) >= 2 and c <= set(range(8,15)) for _, _, c in addons)
    assert all(c & set(range(9,14)) for _,_,c in addons)
    assert next(c for e,_,c in addons if e==(13,8)) == set(range(9,14))
    assert 7//min(len(c) for _, _, c in addons) <= 3
    best = []
    for k in range(4):
        scores = (
            len(set().union(*(e[1] for e in edges)))
            for edges in combinations(addons, k)
            if all(x[2].isdisjoint(y[2]) for x, y in combinations(edges, 2))
        )
        best.append(max(best[-1:] + list(scores)))
    assert best == [0, 2, 2, 3]
    proposed = [(1, 2), (4, 9), (6, 5)]
    chosen = [e for e in addons if e[0] in proposed]
    assert len(chosen) == 3
    assert all(x[2].isdisjoint(y[2]) for x, y in combinations(chosen, 2))
    assert set().union(*(e[1] for e in chosen)) == {1, 3, 4}


def check_supported():
    qs = ((0,7,1,2), (0,7,5,6), (2,4,3,5))
    moves = list(possible_additions(CATERPILLAR, qs))
    assert Counter(tuple(sorted(g)) for _, g, _ in moves) == {
        (1,): 10, (2,): 18, (3,): 14, (1,2): 3,
    }
    spine = set(range(9,14))
    assert all(path & spine and (len(g) == 1 or spine <= path) for _,g,path in moves)
    chosen = [e for e in moves if e[0] in [(1,2), (4,9), (6,5)]]
    assert len(chosen) == 3
    assert all(x[2].isdisjoint(y[2]) for x,y in combinations(chosen, 2))
    assert set().union(*(e[1] for e in chosen)) == {1,2,3}
    assert [(e,g) for e,g,c in moves if e == (0,7)] == [((0,7),{1,2})]


def independent_triangle():
    p, g = F(99,100), F(3,4)
    cross = p*(g*g*p/3 + (1-g)**2*p/6 + g*(1-g)*F(5,6))
    assert (1-2*cross, cross, 3*cross-1) == (
        F(48427,160000), F(111573,320000), F(14719,320000))


def check_local_witnesses():
    w = ((0, 2, 1, 3), (4, 6, 5, 7))
    addons = list(possible_additions(TWO_GRAFTS, w))
    support1 = {e for e, g, _ in addons if 1 in g}
    support2 = {e for e, g, _ in addons if 2 in g}
    assert support1 and support2 and support1.isdisjoint(support2)
    moves = [e for e in addons if e[0] in ((0, 2), (4, 6))]
    assert moves[0][2].isdisjoint(moves[1][2])


def excess(mass, q):
    return mass[q] - min(mass)


def check_mixture_and_screen():
    grid = (F(1, 11), F(2, 7), F(1, 2), F(4, 5), F(8, 9))
    for w, s1, s2, q1, q2 in product(grid, grid, grid, range(3), range(3)):
        common = (w*s1 + (1-w)*s2) / 3
        extra = tuple(
            (w*(1-s1) if q == q1 else 0) + ((1-w)*(1-s2) if q == q2 else 0)
            for q in range(3)
        )
        true = tuple(common + w for w in extra)
        assert sum(true) == 1
        assert tuple(excess(true, q) for q in range(3)) == extra
        for a, b in product(range(3), repeat=2):
            shifted = list(true)
            delta = shifted[a] / 10
            shifted[a] -= delta
            shifted[b] += delta
            noise = max(
                abs((true[q]-true[r])-(shifted[q]-shifted[r]))
                for q, r in product(range(3), repeat=2)
            )
            assert noise <= 2*delta
            for q in range(3):
                assert abs(excess(shifted, q)-extra[q]) <= noise


def check_nonidentifiability():
    grid = (F(1, 11), F(2, 7), F(1, 2), F(4, 5))
    for w, s, t, joined, separate in product(grid, repeat=5):
        survival = (1-w)*s + w*s*t
        mix = (1-w)*((1-s)*joined+s*separate) + w*((1-s*t)*joined+s*t*separate)
        assert 0 < survival < 1 and mix == (1-survival)*joined+survival*separate
    base = (F(1, 2), F(1, 3), F(1, 6))
    alternate = (F(0), F(1, 3), F(2, 3))
    for w, loci in product(grid, range(1, 6)):
        p = tuple((1-w)*a + w*b for a, b in zip(base, alternate))
        tv = sum(
            abs(prod(p[x] for x in row) - prod(base[x] for x in row))
            for row in product(range(3), repeat=loci)
        ) / 2
        delta = sum(abs(a-b) for a,b in zip(base,alternate))/2
        assert tv <= 1-(1-w*delta)**loci <= 1-(1-w)**loci


def check_statements():
    lean = Path(__file__).resolve().parents[1] / "lean"
    name = "CamusQuartetStop"
    registry = lean / "palomar" / name
    def declarations(s):
        matches = re.findall(r"^theorem (\w+)\s+([\s\S]*?)(?= := by\s*\n)", s, re.M)
        assert len(matches) == len(dict(matches))
        return {k: t.split() for k,t in matches}

    library = '\n'.join(f.read_text() for f in sorted((lean/name).glob('*.lean')))
    challenge = (registry/'Challenge.lean').read_text()
    solution = (registry/'Solution.lean').read_text()
    goals = declarations(challenge)
    assert goals == declarations(library) == declarations(solution)
    expected = json.loads((registry / 'comparator.json').read_text())['theorem_names']
    assert set(goals) == {s.split('.')[-1] for s in expected}
    assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', library + solution)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_supported()
    independent_triangle()
    check_plateau()
    check_local_witnesses()
    check_mixture_and_screen()
    check_nonidentifiability()
    check_statements()
    print("Plateau, separation, sampling model, testing bounds and Lean signatures agree.")
