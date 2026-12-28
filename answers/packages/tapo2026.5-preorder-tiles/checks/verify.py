#!/usr/bin/env python3
"""Compare a tiled source-matched BME update with exact direct subtree averages."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from preorder_tiles import PreorderMatrix, interval_runs, tree_geometry


def pair(a, b):
    return tuple(sorted((a, b)))


def data(taxa):
    rng = Random(2945)
    return {pair(a, b): Fraction(rng.randrange(1, 40), 13)
            for a, b in combinations(taxa, 2)}


def exact_averages(children, dissimilarity):
    order, _, _, parent = tree_geometry(children)
    rank = {x: i for i, x in enumerate(order)}
    anchor = -1
    parent[0] = anchor
    graph = {anchor: [0]}
    for a in order:
        graph[a] = [parent[a], *children.get(a, ())]

    @lru_cache(None)
    def distribution(a, previous):
        others = [b for b in graph[a] if b != previous]
        if not others:
            return {a: Fraction(1)}
        result = {}
        for b in others:
            result.update({x: weight / 2 for x, weight in distribution(b, a).items()})
        return result

    def average(profile, second):
        return sum(u * v * dissimilarity[pair(x, y)]
                   for x, u in profile.items() for y, v in second.items())

    @lru_cache(None)
    def ancestry(a, b):
        return a == b or (b != anchor and ancestry(a, parent[b]))

    def cell(a, b):
        if rank[a] > rank[b]:
            a, b = b, a
        if ancestry(a, b):
            return average(distribution(parent[a], a), distribution(b, parent[b]))
        return average(distribution(a, parent[a]), distribution(b, parent[b]))

    def incoming(a, taxon, upper=False):
        if upper:
            profile = distribution(parent[a], a)
        else:
            profile = distribution(a, parent[a])
        return sum(w * dissimilarity[pair(x, taxon)] for x, w in profile.items())

    return cell, incoming, ancestry


def old_flat(matrix, children, target, incoming):
    """Source flat phase. Keep new-node values in scratch until their slots exist."""
    order, _, _, parent = tree_geometry(children)
    link, taxon = len(order), len(order) + 1
    _, _, ancestor = exact_averages(children, {})
    contrasts = {}
    seeds = {}

    if target == 0:
        left, right = children[0]
        seeds[pair(0, link)] = (matrix.get(0, left) + matrix.get(0, right)) / 2
        seeds[pair(0, taxon)] = incoming(0, taxon, upper=True)
        seeds[pair(link, taxon)] = incoming(0, taxon)
    else:
        par = parent[target]
        sibling = next(a for a in children[par] if a != target)
        seeds[pair(link, target)] = (matrix.get(sibling, target) + matrix.get(par, target)) / 2
        seeds[pair(target, taxon)] = incoming(target, taxon)
        seeds[pair(link, taxon)] = incoming(target, taxon, upper=True)

    for a in order:
        if a == target:
            continue
        before = matrix.get(a, target)
        value = incoming(a, taxon, upper=ancestor(a, target))
        contrasts[a] = value - before
        seeds[pair(a, taxon)] = value
        if target and ancestor(target, a):
            seeds[pair(a, link)] = before
            matrix.put(a, target, (value + before) / 2)
        else:
            seeds[pair(a, link)] = (value + before) / 2
    return contrasts, seeds


def insert_taxon(layout, children, target, seeds):
    order, size, _, parent = tree_geometry(children)
    link, taxon = len(order), len(order) + 1
    if target == 0:
        children[link] = children[0]
        children[0] = (link, taxon)
        layout.insert(link, 1)
        layout.insert(taxon, len(order) + 1)
    else:
        par = parent[target]
        children[par] = tuple(link if a == target else a for a in children[par])
        children[link] = (target, taxon)
        position = order.index(target)
        layout.insert(link, position)
        layout.insert(taxon, position + size[target] + 1)
    for (a, b), value in seeds.items():
        layout.put(a, b, value)


def one_run(capacity, targets):
    children = {0: (1, 2)}
    matrix = PreorderMatrix(capacity)
    distances = data(range(-1, len(targets) * 2 + 3))
    order = [0, 1, 2]
    for i, a in enumerate(order):
        matrix.insert(a, i)
    cell, incoming, _ = exact_averages(children, distances)
    for a, b in combinations(order, 2):
        matrix.put(a, b, cell(a, b))

    writes = 0
    for step, choose in enumerate(targets):
        order, _, _, _ = tree_geometry(children)
        target = choose(order)
        contrast, seeds = old_flat(matrix, children, target, incoming)
        runs = interval_runs(children, target)
        touched = [pair(u, v) for u, lo, hi, _ in runs for v in order[lo:hi]]
        assert len(touched) == len(set(touched))
        count, fragments, packets = matrix.schedule(runs, contrast, reverse_packets=step % 2)
        assert count == len(touched)
        assert packets <= fragments <= 2 * len(runs) + count / (capacity // 2)
        insert_taxon(matrix, children, target, seeds)
        order, _, _, _ = tree_geometry(children)
        assert matrix.layout() == order
        cell, incoming, _ = exact_averages(children, distances)
        for a, b in combinations(order, 2):
            assert matrix.get(a, b) == cell(a, b), (step, target, a, b)
            writes += 1
    return writes, matrix.next_id - 1


def slice_counts():
    """A legal BME shape with a long horizontal constant-column stream."""
    capacity = 8
    line = capacity ** 2
    layout = PreorderMatrix(capacity)
    children = {0: (1, 2)}
    for rank, a in enumerate((0, 1, 2)):
        layout.insert(a, rank)
    # First create a right clade containing the eventual target, then make the
    # left clade large. The chosen ancestor is on the right, so the horizontal
    # updates use one fixed native column and many scattered native rows.
    insert_taxon(layout, children, 2, {})
    for _ in range(240):
        insert_taxon(layout, children, 1, {})
    order, _, _, _ = tree_geometry(children)
    target = 2
    left_stream = next((a, order[lo:hi]) for a, lo, hi, _ in interval_runs(children, target)
                       if a == 3 and lo == 0)
    a, rows = left_stream
    stride = len(order)
    native_lines = {(x * stride + a) // line for x in rows}
    tile_lines = {layout.coordinate(a, x)[0] for x in rows}
    assert len(native_lines) == len(rows)
    assert len(tile_lines) < len(native_lines) / 3
    return len(rows), len(native_lines), len(tile_lines)


def run():
    rng = Random(7391)
    choices = [
        [lambda seq: seq[0]] * 9,
        [lambda seq: seq[-1]] * 18,
        [lambda seq: seq[1]] * 18,
        [lambda seq: rng.choice(seq) for _ in range(30)],
        [lambda seq: rng.choice(seq) for _ in range(24)],
    ]
    tests = [one_run(s, targets) for s, targets in zip((2, 3, 4, 6, 8), choices)]
    rows, original, tiled = slice_counts()
    print(f"PASS: {sum(a for a, _ in tests)} exact cell checks and {sum(b for _, b in tests)} splits")
    print(f"Native horizontal stream of {rows} entries uses {original} row-major lines and {tiled} tiled lines")


if __name__ == "__main__":
    run()
