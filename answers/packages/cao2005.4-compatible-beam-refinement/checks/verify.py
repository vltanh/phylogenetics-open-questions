#!/usr/bin/env python3
"""Check compressed algorithms against independent small path enumeration."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from random import Random

from refine import Beam, optimize_area_disjoint, optimize_full_height, realize_disjoint


def selections(n):
    for mask in range(1 << n):
        yield frozenset(i for i in range(n) if (mask >> i) & 1)


@lru_cache(None)
def raw_paths(lengths, prefix):
    active = [r for r, (p, n) in enumerate(zip(prefix, lengths)) if p < n]
    paths = []
    for size in range(1, len(active)+1):
        for rows in combinations(active, size):
            new = tuple(p + (r in rows) for r, p in enumerate(prefix))
            column = frozenset((r, prefix[r]) for r in rows)
            paths.extend((column,) + tail for tail in raw_paths(lengths, new))
    return tuple(paths) if active else ((),)


def positions(path):
    return {residue: column for column, residues in enumerate(path) for residue in residues}


def occurs(loc, beam):
    first_row, first_start = beam.starts[0]
    first = loc[first_row, first_start]
    return all(loc[r, s+j] == first+j for r, s in beam.starts for j in range(beam.width))


def occupied(beam):
    return {(r, s+j) for r, s in beam.starts for j in range(beam.width)}


def brute(lengths, beams):
    """Return optima with every selected cut using its own residues."""
    weights = [b.area for b in beams]
    residues = [occupied(b) for b in beams]
    possible = [(s, sum(weights[i] for i in s)) for s in selections(len(beams))
                if all(residues[i].isdisjoint(residues[j]) for i, j in combinations(s, 2))]
    area, bar = 0, Fraction(0)
    feasible_subsets = set()
    for path in raw_paths(lengths, (0,) * len(lengths)):
        loc = positions(path)
        present = {i for i, b in enumerate(beams) if occurs(loc, b)}
        for subset, weight in possible:
            if subset <= present:
                feasible_subsets.add(subset)
                area = max(area, weight)
                bar = max(bar, Fraction(weight, len(path) * len(lengths)))
    return area, bar, feasible_subsets


def verify_realization(lengths, beams, chosen):
    path = tuple(realize_disjoint(lengths, beams, chosen))
    loc = positions(path)
    assert sum(map(len, path)) == sum(lengths) == len(loc)
    assert all(loc[r, s] < loc[r, s+1] for r, n in enumerate(lengths) for s in range(n-1))
    assert all(occurs(loc, beams[i]) for i in chosen)


def digraph_instance(n, arcs, height=None):
    labels = [(a,b) for a,b in arcs]
    if height is not None:
        for v in range(n):
            degree = sum(v in row for row in labels)
            assert degree <= height
            labels += [(v,)] * (height-degree)
    beams = [Beam(1, tuple((r,row.index(v)) for r,row in enumerate(labels) if v in row))
             for v in range(n)]
    return tuple(map(len, labels)), beams


def directed_acyclic(vertices, arcs):
    reach = {(u,v) for u,v in arcs if u in vertices and v in vertices}
    for z in vertices:
        reach |= {(i,j) for i in vertices for j in vertices if (i,z) in reach and (z,j) in reach}
    return all((i,i) not in reach for i in vertices)


def star(leaves):
    labels = []
    for leaf in range(1, leaves+1):
        labels.extend([(0, 0, leaf), (leaf, 0, 0)])
    for leaf in range(1, leaves+1):
        labels.extend([(leaf,)] * (2*leaves-2))
    beams = [Beam(2 if v == 0 else 1,
                  tuple((r,row.index(v)) for r,row in enumerate(labels) if v in row))
             for v in range(leaves+1)]
    return tuple(map(len, labels)), beams


def main():
    rng = Random(17)
    n_full = n_partial = 0
    for lengths in [(2, 2), (3, 3), (2, 2, 2)]:
        library = [Beam(w, tuple(enumerate(starts))) for w in range(1,min(lengths)+1)
                   for starts in product(*(range(n-w+1) for n in lengths))]
        for _ in range(30):
            beams = rng.sample(library, rng.randrange(len(library)+1))
            area, bar, subsets = brute(lengths, beams)
            a, width_a, _ = optimize_full_height(lengths, beams, "area")
            b, width_b, length_b = optimize_full_height(lengths, beams, "bar")
            assert frozenset(a) in subsets and frozenset(b) in subsets
            assert width_a * len(lengths) == area
            assert Fraction(width_b, length_b) == bar
            n_full += 1

    for lengths in [(2, 2, 2), (2, 2, 1, 1), (1, 1, 1, 1)]:
        for _ in range(35):
            budget = list(lengths)
            beams = []
            while sum(p > 0 for p in budget) >= 2:
                rows = [r for r, p in enumerate(budget) if p]
                rows = rng.sample(rows, rng.randrange(2, len(rows)+1))
                width = rng.randint(1, min(budget[r] for r in rows))
                beams.append(Beam(width, tuple((r, lengths[r]-budget[r]) for r in rows)))
                for r in rows:
                    budget[r] -= width
            rng.shuffle(beams)
            # Reverse the occupied layout in some rows to create precedence cycles.
            reversed_rows = {r for r in range(len(lengths)) if rng.randrange(2)}
            beams = [Beam(b.width, tuple((r, lengths[r]-p-b.width if r in reversed_rows else p)
                                         for r,p in b.starts)) for b in beams]
            area, _, subsets = brute(lengths, beams)
            chosen = optimize_area_disjoint(lengths, beams)
            assert chosen in subsets and sum(beams[i].area for i in chosen) == area
            verify_realization(lengths, beams, chosen)
            n_partial += 1

    arrows = [(a,b) for a in range(3) for b in range(3) if a != b]
    for indices in selections(len(arrows)):
        arcs = [arrows[i] for i in indices]
        lengths, beams = digraph_instance(3, arcs, 4)
        chosen = optimize_area_disjoint(lengths, beams)
        expected = max(len(s) for s in selections(3) if directed_acyclic(s, arcs))
        assert len(chosen) == expected and directed_acyclic(chosen, arcs)
        verify_realization(lengths, beams, chosen)

    for n in range(2, 6):
        edges = list(combinations(range(n), 2))
        for selected in selections(len(edges)):
            graph = [edges[i] for i in selected]
            if any(sum(v in edge for edge in graph) > 3 for v in range(n)):
                continue
            lengths, beams = digraph_instance(n, graph + [(v,u) for u,v in graph], 6)
            chosen = optimize_area_disjoint(lengths, beams)
            indep = max(len(s) for s in selections(n) if all(not {a,b} <= s for a,b in graph))
            assert len(chosen) == indep and all(not {a,b} <= chosen for a,b in graph)
            rail = sum(lengths)
            assert len(tuple(realize_disjoint(lengths, beams, chosen))) <= rail

    three_cycle = [(0,1), (1,2), (2,0)]
    lens, beams = digraph_instance(3, three_cycle)
    _, _, possible = brute(lens, beams)
    assert all(s in possible for s in selections(3) if len(s) <= 2)
    assert frozenset(range(3)) not in possible

    for leaves in range(3, 10):
        lens, beams = star(leaves)
        greedy = max(range(len(beams)), key=lambda b: beams[b].width)
        assert greedy == 0 and beams[greedy].area == 4*leaves
        optimum = optimize_area_disjoint(lens, beams)
        assert optimum == frozenset(range(1, leaves+1))
        assert sum(beams[i].area for i in optimum) == 2*leaves*leaves

    ten = (10, 10)
    candidates = [Beam(3, ((0, 0), (1, 7))), Beam(2, ((0, 4), (1, 4)))]
    assert optimize_full_height(ten, candidates, "area") == ((0,), 3, 17)
    assert optimize_full_height(ten, candidates, "bar") == ((1,), 2, 10)

    big = 10**12
    far_beam = Beam(big // 2, ((0, big // 4), (1, big // 4)))
    assert optimize_full_height((big, big), [far_beam], "bar") == ((0,), big//2, big)
    print(f"{n_full} full-height area and BAR comparisons, {n_partial} disjoint-pool comparisons")
    print("64 directed graphs, all subcubic graphs on 2–5 vertices, seven stars,")
    print("three-beam cycle, area-versus-BAR example and trillion-position test passed.")


if __name__ == "__main__":
    main()
