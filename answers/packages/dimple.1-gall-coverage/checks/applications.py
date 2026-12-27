"""Executable checks for guide recovery, exposure, alignment and mixed data."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb
import random

from critical import critical_pair, anchored_positions
from factor import extract, stem, terminal
from gall_coverage import block_colors, first_fit, gall, induced, predecessors, schedule
from guide import (action, arc_action, canonical, expand, generators, guide_witness, level_three_pair,
                   mask_key, sides, simple_networks, split, uniform_order, witness)
from ideal import feasible_prefixes, obstructions, subsets, witnesses
from laws import gall_law, infer_gall, read_pivot


def check_orders(stats):
    for k in range(1, 5):
        for n in range(3, 9):
            assert uniform_order(n, k) == (3 if n == 3 or k < 3 else 4)
            stats["uniform_thresholds"] += 1
    for n in (5, 6, 20, 1000):
        assert uniform_order(n, 3*n-9) == uniform_order(n, 10*n) == n
    assert critical_pair(3) is not None
    assert critical_pair(4) is None
    stats["critical_rank_searches"] += 2

    for n, k in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2)):
        labels = tuple(range(n))
        width = min(n, 3)
        masks = list(combinations(labels, width))
        images = set()
        for net in simple_networks(labels, k):
            key = mask_key(net, masks)
            assert key not in images
            images.add(key)
            stats["generated_simple_components"] += 1
        assert witness(labels, k, masks) is None
        if n > 2:
            pair = witness(labels, k, masks[:-1])
            assert pair is not None and canonical(*pair[0]) != canonical(*pair[1])
            assert mask_key(pair[0], masks[:-1]) == mask_key(pair[1], masks[:-1])

    guide = ((0, 1, 2), (3, 4), 5)
    good = [(0, 1, 2), (0, 3, 5), (3, 4)]
    assert guide_witness(guide, 1, good) is None
    for i, path in enumerate(((0,), (), (1,))):
        conflict = guide_witness(guide, 1, good[:i]+good[i+1:])
        assert conflict is not None and conflict[0] == path
        stats["guide_failures_detected"] += 1


def check_actions(stats):
    # Unlabelled counts tabulated by Gambette for the binary generators.
    for rank, expected in enumerate((1, 4, 65, 1993), 1):
        assert len(generators(rank)) == expected
        if rank == 1:
            continue
        for g in generators(rank):
            tips, marks, a = anchored_positions(g)
            h = rank - a
            vertices = action(g)
            arcs = tuple(arc_action(g))
            assert all(len(set(p)) == len(p) for p in arcs)
            assert len(arcs) == len(set(arcs))
            fixed = {i for i in range(len(g)) if all(p[i] == i for p in vertices)}
            indeg = Counter(v for out in g for v in out)
            pairs = sides(g)
            slots = list(zip(*arcs))
            incoming = [[i for i, (_, v) in enumerate(pairs) if v == u] for u in range(len(g))]
            outgoing = [[i for i, (v, _) in enumerate(pairs) if v == u] for u in range(len(g))]
            orbit_size = [len(set(row)) for row in zip(*vertices)]
            f = e = spare = b = c = r = 0
            for u in range(len(g)):
                if min(p[u] for p in vertices) != u:
                    continue
                size = orbit_size[u]
                if indeg[u] == 2:
                    i, j = incoming[u]
                    folded = j in slots[i]
                    b += int(size > 1 and not folded)
                    c += int(size == 2 and folded)
                    r += int(u in fixed)
                else:
                    i, j = outgoing[u]
                    if j in slots[i]:
                        f += size
                        e += int(u in fixed)
                    else:
                        spare += max(0, size-2)
            r -= a
            assert f + spare + a + r + 2*b == rank + e
            assert e <= r + 2*b or (e == 1 and r == b == 0)
            assert len(vertices) <= 2**h or (h == 0 and e == 1 and len(vertices) == 2)
            stabilizers = {tuple(i == j for j in slot) for i, slot in enumerate(slots)
                           if len(set(slot)) == 2}
            assert len(stabilizers) <= e + c
            if h >= 2:
                assert e + c <= h
            # A protected generator, one further ordinary placement, and
            # projection of shorter observations through it.
            for j in (0, len(pairs)-1):
                words = marks.copy()
                words[j] += (a,)
                net = expand(g, tips, words)
                assert induced(*net, range(a+1)) == net
                full = len([v for v in predecessors(net[1]).values() if len(v) == 2])
                assert full == rank
                if a >= 2:
                    anchored = expand(g, tips, marks)
                    assert canonical(*induced(*net, range(a))) == canonical(*anchored)
                stats["exposed_generators"] += 1
            stats["generator_actions"] += 1


def _attach(network, x, child, name):
    """Replace leaf x by a disjoint copy of a network."""
    root, graph = network
    u, sub = child
    old = ("leaf", x)
    renamed = {v: (name, v) if out else v for v, out in sub.items()}
    assert set(renamed.values()).isdisjoint(set(graph)-{old})
    result = {v: {w if w != old else renamed[u] for w in out}
              for v, out in graph.items() if v != old}
    result.update({renamed[v]: {renamed[w] for w in out} for v, out in sub.items()})
    return root, result


def _unary(x):
    return (0, {0: {1, 2}, 1: {2, 3}, 2: {3}, 3: {("leaf", x)}, ("leaf", x): set()})


def check_hidden(stats, isomorphic):
    # A unary root blob has no effect on any rooted restriction.
    base = split((0, 1))
    wrapped = _attach(_unary(0), 0, base, "bottom")
    assert not isomorphic(base, wrapped)
    for mask in ((0,), (1,), (0, 1)):
        assert isomorphic(induced(*base, mask), induced(*wrapped, mask))
    # Any proper mask, even with an outside label, fails on the quartet.
    left, right = level_three_pair(range(4))
    for A in subsets(range(4)):
        if 0 < len(A) < 4:
            assert isomorphic(stem(left, A), stem(right, A))
            stats["quartet_stem_agreements"] += 1
    # Nontrivial suffixes on both sides and between two nested branching
    # components. Family representatives vary from mask to mask.
    rng = random.Random(8043)
    pool = list(simple_networks(range(3), 2))
    upper = list(simple_networks(range(4), 2))
    spurious = ((1, 5), (2, 3), (3, 4), (4,), (5,), ())
    example = expand(spurious, [0], [(), (1, 3), (), (), (), (), (), (2,)])
    token = canonical(*_unary(0))
    has_spur = has_path = False
    for trial in range(140):
        v = example if trial % 7 == 0 else rng.choice(upper)
        w = rng.choice(pool)
        stem_w = [terminal(stem(w, [i]), i) for i in range(3)]
        has_path |= any(stem_w)
        has_spur |= any(terminal(induced(*v, (i, j)), i)
                        for i in range(4) for j in range(4) if i != j)
        lengths = [rng.randrange(3) for _ in range(7)]
        net = w
        for i in range(3):
            for j in range(lengths[i]):
                net = _attach(net, i, _unary(i), ("inner", i, j))
        for i in range(lengths[3]):
            net = _attach(_unary(0), 0, net, ("before", i))
        # Shift the outside leaves before inserting the inner component.
        root, graph = v
        shifted = {u: (u if graph[u] or u[1] == 0 else ("leaf", u[1]+2)) for u in graph}
        parent = root, {shifted[u]: {shifted[z] for z in ch} for u, ch in graph.items()}
        net = _attach(parent, 0, net, ("child", trial))
        for i in range(4, 7):
            for j in range(lengths[i]):
                net = _attach(net, i-1, _unary(i-1), ("outer", i, j))
        guide = ((0, 1, 2), 3, 4, 5)
        inner_masks = list(combinations(range(3), 2))
        outer_masks = list(combinations(range(4), 2))
        if trial % 2:
            outer_masks += [(0, 1, 2), (1, 2, 3)]
        family = inner_masks + [tuple(rng.randrange(3) if c == 0 else c+2 for c in A)
                                for A in outer_masks]
        data = [(Y, induced(*net, Y)) for Y in family]
        recovered = extract(guide, data)
        for graph, key, masks, sizes in ((w, (0,), inner_masks, lengths[:3]),
                                         (v, (), outer_masks, lengths[3:])):
            chains, records = recovered[key]
            assert chains == tuple((token,)*n for n in sizes)
            assert records == {frozenset(A): canonical(*induced(*graph, A)) for A in masks}
            stats["recovered_guide_sites"] += 1
    assert has_path and has_spur


def check_laws(stats, all_galls):
    for n in range(3, 7):
        labels = tuple(range(n))
        for h, left, right in all_galls(labels):
            arms = frozenset((left, right))
            depth = {x: Fraction(i+1, len(side)+2)
                     for side in arms for i, x in enumerate(side)}
            query = gall_law(h, left, right, Fraction(3, 7), depth)
            for A in combinations(labels, 3):
                p = query(*A)
                assert sum(p.values()) == 1 and min(p.values()) > 0
                assert (sum(v == min(p.values()) for v in p.values()) == 1) == (h in A)
            for x in labels:
                if x != h:
                    mark, a, b = read_pivot(labels, h, x, query)
                    assert h == mark and arms == frozenset((a, b))
                    stats["pivot_laws"] += 1
            if n >= 4:
                mark, a, b = infer_gall(labels, query)
                assert h == mark and arms == frozenset((a, b))
                stats["hybrid_decoders"] += 1
    q = Fraction(1, 2)
    a = gall_law(0, [1, 2], [], q, {1: q, 2: Fraction(3, 4)})
    b = gall_law(1, [0, 2], [], q, {0: q, 2: Fraction(3, 4)})
    assert a(0, 1, 2) == b(0, 1, 2)


def check_menus(stats):
    X = tuple(range(5))
    worlds = [gall(0, arm, (3, 4)) for arm in ((1, 2), (2, 1))]
    obs = lambda i, A: canonical(*induced(*worlds[i], A)) if A else ()
    assert witnesses(X, 0, 1, obs) == (frozenset((0, 1, 2)),)
    for Y in subsets(X):
        for aux in (lambda _: 0, lambda i: i):
            bad = list(obstructions(X, (0, 1), [Y], lambda i: i, aux, obs))
            assert bool(bad) == (aux(0) == aux(1) and obs(0, Y) == obs(1, Y))
            stats["auxiliary_menus"] += 1
    for weights in product((1, 2, 3), repeat=4):
        for mask, order in feasible_prefixes(range(4), 4, weights.__getitem__, lambda i: (i,)):
            first = first_fit(((i, weights[i]) for i in order), 4)[0]
            assert mask <= set(first)
            stats["first_bin_prefixes"] += 1
    for m in range(3, 25):
        for color in block_colors(m).values():
            assert len(set().union(*map(set, color))) == 3*len(color)
    for n in range(1, 15):
        for d in range(1, min(5, n)+1):
            for s in range(d, n+1):
                m = ceil(n / (s // d))
                q = n // s
                count = 0
                covered = set()
                for order in schedule(range(n), s, d):
                    groups = first_fit(((i, 1) for i in order), s)
                    for group in groups:
                        covered.update(combinations(sorted(group), d))
                    count += 1
                assert count <= d*comb(m-1, d-1)+comb(m, d)//q+1
                assert len(covered) == comb(n, d)
                assert count*(q*comb(s, d)+comb(n%s, d)) >= comb(n, d)
                stats["general_schedules"] += 1
