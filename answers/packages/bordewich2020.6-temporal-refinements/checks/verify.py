"""Differential search, chart invariants and direct switching checks."""

from itertools import combinations, product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algorithm"))

from temporal import (chart, chains, forced, minimum_cover, near_ends, obstructions,
                      picking, profile_statistics, refinements, row_key, search,
                      separate, shared, sweep)


def verify_graph(network, taxa, rows, expected, binary):
    root, times, arcs = network
    nodes = set(times)
    assert root in nodes and taxa <= nodes
    assert all(u in nodes and v in nodes and u != v for u, v in arcs)
    up = {x: {u for u, v in arcs if v == x} for x in nodes}
    down = {x: {v for u, v in arcs if u == x} for x in nodes}
    retic = {x for x in nodes if len(up[x]) > 1}
    assert len(arcs) + 1 - len(nodes) == expected
    assert sum(len(up[x]) - 1 for x in retic) == expected
    for v in nodes:
        assert (not up[v]) == (v == root)
        assert (not down[v]) == (v in taxa)
        assert not down[v] or down[v] - retic
        if v in retic:
            assert len(down[v]) == 1 and (not binary or len(up[v]) == 2)
        elif down[v]:
            assert len(down[v]) == 2
    for a, b in arcs:
        assert times[a] == times[b] if b in retic else times[a] < times[b]
    order = sorted(nodes, key=lambda x: (times[x], x in retic, x), reverse=True)
    choices = sorted(retic)
    displays = set()
    for selected in product(*(up[v] for v in choices)):
        parent = dict(zip(choices, selected))
        below = {}
        for v in order:
            if v in taxa:
                below[v] = frozenset((v,))
            else:
                surviving = [w for w in down[v] if parent.get(w, v) == v]
                below[v] = frozenset().union(*(below[w] for w in surviving))
                assert below[v]
        assert below[root] == taxa
        tree = frozenset(s for s in below.values() if 1 < len(s) < len(taxa))
        assert len(tree) == max(0, len(taxa) - 2)
        displays.add(tree)
    assert all(any(row <= tree for tree in displays) for row in rows)


def check_chart(taxa, profile):
    sides = chart(taxa, profile)
    assert sorted(y for a in sides for y in a) == sorted(taxa)
    for row in profile:
        for c in row:
            assert sum(bool(c.intersection(a)) and not c.issuperset(a) for a in sides) <= 1
            for a in sides:
                assert [x in c for x in a] == sorted(x in c for x in a)
                for i, j in combinations(range(len(a)), 2):
                    if a[i] in c or a[j] not in c:
                        continue
                    for d in row:
                        if a[j] in d:
                            assert (c - d).issubset(a[i:j + 1])

    for x in taxa:
        allowed = [{y for y in taxa - {x} if all(len(c & {x, y}) != 1 for c in t)}
                   for t in profile]
        expected = next((n for n in range(1, len(taxa))
                         if any(all(s.intersection(p) for s in allowed)
                                for p in combinations(taxa - {x}, n))), None)
        result = minimum_cover(taxa, profile, sides, x, len(taxa))
        assert (len(result) if result else None) == expected, (x, profile)
        if result:
            assert set(result) <= taxa - {x} and all(s.intersection(result) for s in allowed)


def differential(taxa, rows, k):
    if not any(shared(taxa, rows)):
        check_chart(taxa, rows)
    for binary in (False, True):
        best = next((i for i in range(k + 1) if picking(taxa, rows, i, binary) is not None), None)
        for budget in {0, k, max(0, (best or 1) - 1)}:
            result = search(taxa, rows, budget, binary)
            assert (result is not None) == (best is not None and best <= budget), (rows, budget, binary)
            if result:
                verify_graph(result, taxa, rows, best, binary)


def all_rows(taxa):
    resolved = refinements(taxa, frozenset())
    rows = {frozenset(p) for t in resolved for n in range(len(t) + 1) for p in combinations(t, n)}
    assert len(resolved) == {1: 1, 2: 1, 3: 3, 4: 15, 5: 105}[len(taxa)]
    for row in rows:
        assert refinements(taxa, row) == {t for t in resolved if row <= t}
        if len(taxa) > 1:
            bottoms, height, degree = profile_statistics(taxa, row)
            if degree > 2:
                assert height > 0 and bottoms > 0
    return sorted(rows, key=row_key)


def family(*rows):
    return frozenset(frozenset(map(frozenset, t)) for t in rows)


def chart_examples():
    taxa = frozenset(range(4))
    clash = family([(0, 1)], [(0, 2)], [(2, 3)])
    f = forced(taxa, clash)
    assert f == {(1, 0), (3, 2)} and not separate(clash, f)
    dirty = family([(0, 1)], [(0, 1, 2), (1, 2)], [(0, 2), (1, 3)],
                   [(1, 2, 3)], [(1, 2, 3), (1, 3)])
    raw = chains(taxa, separate(dirty, forced(taxa, dirty)))
    assert set(obstructions(dirty, raw)) == {(3, 1)}
    assert all(len(a) == 1 for a in chart(taxa, dirty))
    instance = family([(0, 1, 2), (0, 2)], [(2, 3)])
    assert minimum_cover(taxa, instance, chart(taxa, instance), 2, 2) == (0, 3)
    assert sweep([{0}, {3}], frozenset(), [(1, 0), (3,)]) == (0, 3)
    assert sweep([{0}, {1}], frozenset(), [(1, 0)]) is None
    assert sweep([{0}, {1}], frozenset((1, 0)), []) == (0, 1)
    for profile in (clash, dirty, instance):
        differential(taxa, profile, 3)


def families():
    for size in range(2, 9):
        taxa = frozenset(range(size + 1))
        rows = family(*[[(i, size)] for i in range(size)])
        net = search(taxa, rows, size - 1, False)
        verify_graph(net, taxa, rows, size - 1, False)
        assert search(taxa, rows, size - 2, False) is None
        if size >= 3:
            assert search(taxa, rows, 2 * size, True) is None
    # Two caterpillars with distinct first cherries and a common long spine.
    x = 2**100 + 37
    taxa = frozenset(range(45)) | {x}
    spine = [tuple(range(i)) + (x,) for i in range(2, 45)]
    profile = family([(x, 0)] + spine, [(x, 1)] + spine, [])
    assert not list(shared(taxa, profile))
    sides = chart(taxa, profile)
    assert max(map(len, sides)) > 35 and len(near_ends(sides, 1)) < len(taxa)
    for binary in (True, False):
        assert search(taxa, profile, 0, binary) is None
        verify_graph(search(taxa, profile, 1, binary), taxa, profile, 1, binary)


def run():
    rng = Random(631)
    for n in range(1, 6):
        taxa = frozenset(range(n))
        rows = all_rows(taxa)
        if n <= 4:
            for size in range(1, min(3, len(rows)) + 1):
                for chosen in combinations(rows, size):
                    differential(taxa, frozenset(chosen), 3)
        if n >= 4:
            for _ in range(125):
                differential(taxa, frozenset(rng.sample(rows, rng.randrange(1, 8))), 4)
        picking.cache_clear()
    chart_examples()
    families()
    print("Direct search, optimal rank, chart intervals, donor covers and switchings passed.")


if __name__ == "__main__":
    run()
