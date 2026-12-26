"""Compare batching with an independent order and priority calculation."""

import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from anneal import acyclic, batch_graph, parallel_anneal, sequential_anneal


def reachability(vertices, arcs):
    reachable = {x: {y for a, y in arcs if a == x} for x in vertices}
    for k in vertices:
        for i in vertices:
            if k in reachable[i]:
                reachable[i].update(reachable[k])
    return reachable


def legal_partition(blocks, residue_arcs):
    owner = {residue: i for i, block in enumerate(blocks) for residue in block}
    arcs = {(owner[x], owner[y]) for x, y in residue_arcs}
    return all(i not in successors for i, successors in reachability(range(len(blocks)), arcs).items())


def priority(terms, move, cutoff):
    cross = [terms.get(frozenset((x, y)), (0, 0)) for x, y in product(*move)]
    numerator = sum(n for n, _ in cross)
    denominator = sum(d for _, d in cross)
    if denominator == 0:
        return (1, Fraction(0)) if numerator > 0 else None
    if numerator < cutoff * denominator:
        return None
    return (0, Fraction(numerator, denominator))


def oracle(rows, terms, cutoff, initial=None):
    residue_arcs = tuple((x, y) for row in rows for x, y in zip(row, row[1:]))
    if initial is None:
        initial = [(x,) for row in rows for x in row]
    blocks = tuple(sorted(tuple(sorted(block)) for block in initial))
    trace = []
    while True:
        best = None
        for left, right in combinations(blocks, 2):
            move = (left, right)
            score = priority(terms, move, cutoff)
            if score is None or (best is not None and score <= best[0]):
                continue
            merged = tuple(sorted(left + right))
            remaining = [block for block in blocks if block not in move]
            next_blocks = tuple(sorted([merged, *remaining]))
            if legal_partition(next_blocks, residue_arcs):
                best = (score, move, next_blocks)
        if best is None:
            return blocks, tuple(trace)
        _, move, blocks = best
        trace.append(move)


def check_traces():
    rows = ((0, 1), (2, 3), (4,))
    cells = [(x, y) for left, right in combinations(rows, 2) for x, y in product(left, right)]
    for entries in product(((0, 0), (1, 1), (1, 0)), repeat=len(cells)):
        terms = dict(zip(cells, entries, strict=True))
        expected = oracle(rows, {frozenset(key): value for key, value in terms.items()}, 1)
        assert sequential_anneal(rows, terms) == expected
        assert parallel_anneal(rows, terms)[:2] == expected

    initial = ((3,), (4, 1), (2,), (0,))
    terms = {(0, 2): (2, 1), (0, 3): (2, 1), (2, 4): (2, 1), (1, 2): (2, 1)}
    expected = oracle(rows, {frozenset(key): value for key, value in terms.items()}, 1, initial)
    assert sequential_anneal(rows, terms, initial=initial) == expected
    assert parallel_anneal(rows, terms, workers=2, initial=initial)[:2] == expected
    return 3 ** len(cells)


def check_dags():
    checks = 0
    vertices = tuple(range(5))
    edges = tuple(combinations(vertices, 2))
    matchings = [
        pairs for pairs in list(combinations(edges, 2)) + [(e,) for e in edges]
        if len(set().union(*map(set, pairs))) == 2 * len(pairs)
    ]
    for present in product((False, True), repeat=len(edges)):
        arcs = {edge for edge, present in zip(edges, present, strict=True) if present}
        reachable = reachability(vertices, arcs)
        for pairs in matchings:
            used = set().union(*map(set, pairs))
            new_blocks = [(x,) for x in vertices if x not in used] + list(pairs)
            quotient_acyclic = legal_partition(new_blocks, arcs)
            assert acyclic(batch_graph(pairs, reachable)) == quotient_acyclic
            checks += 1
    return checks


if __name__ == "__main__":
    print(json.dumps({
        "ternary_priority_arrays": check_traces(),
        "noncanonical_anchor_partition": True,
        "dag_matching_quotients": check_dags(),
    }, indent=2))
