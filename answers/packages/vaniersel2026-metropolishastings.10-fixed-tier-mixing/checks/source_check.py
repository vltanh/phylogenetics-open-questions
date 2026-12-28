"""Check topology multiplicities, proposal ratios, ladder paths and tree coordinates."""

from collections import Counter
from fractions import Fraction
from itertools import permutations
from random import Random

from growth import grow, tree_edits, words
from local_walk import TREE, RETIC, canonical, is_acyclic, neighborhoods, simple_seed
from source_walk import (TAIL, HEAD, PLUS, MINUS, automorphisms, propose,
                         ladder_path, raw_proposals)


def brute_aut(kinds, arcs):
    tree = [v for v, k in enumerate(kinds) if k == TREE]
    retic = [v for v, k in enumerate(kinds) if k == RETIC]
    count = 0
    for t in permutations(tree):
        for h in permutations(retic):
            renaming = dict(zip(tree + retic, t + h, strict=True))
            if all((renaming.get(u, u), renaming.get(v, v)) in arcs for u, v in arcs):
                count += 1
    return count


def check_ladder(kinds, arcs):
    r = kinds.count(RETIC)
    edits = list(ladder_path(kinds, arcs))
    assert len(edits) <= 3*r+2
    for _, _, _, arcset in edits:
        assert len(arcset) == len(arcs) == len(set(arcset))
        assert is_acyclic(kinds, arcset)
        arcs = arcset

    for i in range(r, -1, -1):
        parents, children = neighborhoods(kinds, arcs)
        split = children[0][0]
        a = kinds.index((3, 0))
        v = a
        for j in range(i):
            t = parents[v][0]
            assert kinds[t] == TREE
            h = next(z for z in children[t] if z != v)
            assert kinds[h] == RETIC
            if j:
                assert h in parents[last]
            else:
                cross = t, h
            v, last = t, h
        assert split in parents[v]
        if i:
            assert split in parents[last]
            kinds, arcs = propose(kinds, arcs, r, MINUS, arcs.index(cross))
            assert kinds.count(RETIC) == i - 1
    return edits


def check_tiers(tiers):
    states = {u: state for tier in tiers for u, state in tier.items()}
    bound = len(tiers) - 1
    rows = {}
    symmetry = {}
    longest = 0
    for u, (kinds, arcs) in states.items():
        symmetry[u] = automorphisms(kinds, arcs)
        assert symmetry[u] == brute_aut(kinds, arcs)
        m = len(arcs)
        for mode in (TAIL, HEAD, PLUS, MINUS):
            row = Counter(canonical(*state)
                          for state in raw_proposals(kinds, arcs, bound, mode))
            assert row.keys() <= states.keys()
            assert row.total() == (m if mode == MINUS else m*m)
            assert row[u] >= (1 if mode == MINUS else m)
            rows[u, mode] = row
        for mode in (TAIL, HEAD):
            for v in rows[u, mode]:
                assert kinds.count(RETIC) == states[v][0].count(RETIC)

    simulation = {}
    for r, tier in enumerate(tiers):
        for mode in (TAIL, HEAD):
            longest_path = 0
            exception = mode == HEAD and r == 0 or mode == TAIL and r == 1 and len(tier) == 2
            for x in tier:
                if exception:
                    assert rows[x, mode].keys() == {x}
                    continue
                distance = {x: 0}
                order = [x]
                for src in order:
                    for dst in rows[src, mode]:
                        if dst not in distance:
                            distance[dst] = distance[src] + 1
                            order.append(dst)
                assert distance.keys() == tier.keys()
                needed = max(distance[dst] for dst in rows[x, 1-mode])
                longest_path = max(longest_path, needed)
            assert longest_path <= (15 if mode == HEAD else 16)
            name = "head" if mode == HEAD else "tail"
            simulation[f"{name}_rank_{r}"] = None if exception else longest_path

    masses = {}
    for x, (kinds, arcs) in states.items():
        out = Counter()
        for mode in (TAIL, HEAD, PLUS, MINUS):
            row = rows[x, mode]
            rev = {PLUS: MINUS, MINUS: PLUS}.get(mode, mode)
            for y, moves in row.items():
                if y != x:
                    assert moves * symmetry[y] == rows[y, rev][x] * symmetry[x]
                out[y] += Fraction(moves, row.total() * (6 if mode in (TAIL, HEAD) else 3))
        assert sum(out.values()) == 1
        masses[x] = out
        steps = check_ladder(kinds, arcs)
        longest = max(longest, len(steps))
        prev = x
        for mode, _, _, arcset in steps:
            image = canonical(kinds, arcset)
            assert image in rows[prev, mode]
            prev = image

    for x, (_, arcs) in states.items():
        m = len(arcs)
        for y, q in masses[x].items():
            other = len(states[y][1])
            ratio = Fraction(symmetry[y], symmetry[x])
            if other > m:
                ratio *= Fraction(m*m, other)
            elif other < m:
                ratio *= Fraction(m, other*other)
            assert q * ratio == masses[y][x]
            assert q * min(1, ratio) == min(q, masses[y][x])
    return {"rank_bound": bound, "longest_ladder_path": longest,
            "proposal_draws": sum(row.total() for row in rows.values()),
            "pure_simulation": simulation,
            "nontrivial_automorphisms": sum(a > 1 for a in symmetry.values())}


def check_growth(n):
    cases = {w: grow(w) for w in words(n)}
    assert len({canonical(*state) for state in cases.values()}) == len(cases)
    checked = 0
    for w, (kinds, arcs) in cases.items():
        for i, c in enumerate(w):
            for d in range(1, 2*(i+2) - 2):
                if c == d:
                    continue
                target = cases[w[:i] + (d,) + w[i+1:]][1]
                edits = list(tree_edits(kinds, arcs, i+2, c, d))
                assert 1 <= len(edits) <= 3 and set(edits[-1]) == set(target)
                checked += 1
    return checked


def random_routes():
    rng = Random(1463)
    tested = 0
    for n, r in ((2, 10), (5, 6), (30, 5), (12, 30)):
        kinds, arcs = simple_seed(n, r)
        for i in range(1000):
            kinds, arcs = propose(kinds, arcs, r, rng.choice((TAIL, HEAD)),
                                  rng.randrange(len(arcs)), rng.randrange(len(arcs)))
            if i % 20 == 0:
                check_ladder(kinds, arcs)
                tested += 1
    return tested
