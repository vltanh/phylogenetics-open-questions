#!/usr/bin/env python3
"""Full rooted-triple-code enumeration matching the prefix proof.

For every three-species subset, choose one of its three rooted triples. Each
prefix is retained exactly when attaching its speciation gadgets to the
original event-labelled gene tree has a GTC completion. A complete compatible
code is decoded by classical BUILD; it specifies one binary species tree.
The existing ownership/contraction routine then produces all valid unresolved
trees without duplicates.

The oracle is solver.completion. Its prototype deliberately recomputes the
published good-split feasibility checks. Polynomial-delay claims use the
published polynomial GTC oracle, not an unmeasured cubic runtime claim about
this Python implementation. A prefix attaches O(n^3) constant-size gadgets.

Run this file to compare both output levels with the separate leaf-insertion
implementation on actual small source-model instances. Standard library only.
"""
from collections import defaultdict
from itertools import combinations, product
import json
import solver


def triple_coordinates(labels):
    """Fixed order and the three exclusive rooted resolutions per coordinate."""
    return tuple(
        (solver.triple(a, b, c), solver.triple(a, c, b), solver.triple(b, c, a))
        for a, b, c in combinations(sorted(labels), 3)
    )


def enumerate_binary_codes(g, stats=None):
    """Enumerate every time-consistent binary species tree exactly once.

    Every recursive call is a feasible prefix. At most three oracle queries
    are made per prefix; incompatible complete codes are never decoded.
    """
    stats = stats if stats is not None else defaultdict(int)
    labels = tuple(sorted(solver.validate_gene(g)))
    coordinates = triple_coordinates(labels)

    def feasible(prefix):
        stats['code_oracle_calls'] = stats.get('code_oracle_calls', 0) + 1
        return solver.completion(solver.attach(g, prefix)) is not None

    if not feasible(()):
        return

    def visit(prefix):
        depth = len(prefix)
        stats['feasible_code_prefixes'] = stats.get('feasible_code_prefixes', 0) + 1
        stats['max_code_depth'] = max(stats.get('max_code_depth', 0), depth)
        if depth == len(coordinates):
            result = solver.build(labels, prefix)
            # These checks make a defect in either oracle or decoder visible.
            assert result is not None and solver.binary(result)
            assert solver.displayed_triples(result) == set(prefix)
            assert solver.time_consistent(g, result)
            stats['code_binary_outputs'] = stats.get('code_binary_outputs', 0) + 1
            yield result
            return
        for choice in coordinates[depth]:
            child = prefix + (choice,)
            if feasible(child):
                yield from visit(child)
            else:
                stats['rejected_code_prefixes'] = stats.get('rejected_code_prefixes', 0) + 1

    yield from visit(())


def enumerate_all_codes(g, stats=None):
    """Full-code binary enumeration followed by canonical owned contractions."""
    stats = stats if stats is not None else defaultdict(int)
    for b in enumerate_binary_codes(g, stats):
        yield from solver.owned_contractions(g, b, stats)


def _event_variants(t):
    """Independent fixture construction, enumerating S/D/T event labels."""
    if isinstance(t, int):
        yield solver.leaf(t)
        return
    assert len(t) == 2
    for a, b in product(_event_variants(t[0]), _event_variants(t[1])):
        yield solver.event('S', a, b)
        yield solver.event('D', a, b)
        yield solver.event('T', (a, True), b)
        yield solver.event('T', a, (b, True))


def verify():
    cases = [solver.leaf(0)]
    for n in (2, 3):
        for b in solver.all_binary(range(n)):
            cases.extend(_event_variants(b))
    # A separate sample of richer four-species transfer/speciation fixtures.
    for b in list(solver.all_binary(range(4)))[::4]:
        cases.extend(list(_event_variants(b))[::13])
    cases.extend([
        # Individually observable components imposing incompatible rooted triples.
        solver.event('D', solver.speciation(((0, 1), 2)),
                     solver.speciation(((0, 2), 1))),
        solver.event('D', solver.event('S', solver.leaf(0), solver.leaf(1)),
                     solver.event('S', solver.leaf(0), solver.leaf(2))),
        solver.event('S', *(solver.leaf(i) for i in range(4))),
        solver.event('T', solver.event('D', solver.leaf(0), solver.leaf(0)),
                     (solver.event('S', solver.leaf(1), solver.leaf(2)), True)),
        solver.speciation(((((0, 1), 2), 3), 4)),
        solver.event('D', *(solver.leaf(i) for i in range(5))),
    ])
    counts = defaultdict(int)
    total_stats = defaultdict(int)
    for g in cases:
        stats = defaultdict(int)
        got_binary = list(enumerate_binary_codes(g, stats))
        reference_binary = list(solver.enumerate_binary(g))
        assert len(got_binary) == len(set(got_binary))
        assert set(got_binary) == set(reference_binary)
        got_all = list(enumerate_all_codes(g))
        reference_all = list(solver.enumerate_all(g))
        assert len(got_all) == len(set(got_all))
        assert set(got_all) == set(reference_all)
        labels = solver.validate_gene(g)
        assert stats['max_code_depth'] <= len(triple_coordinates(labels))
        counts['gene_instances'] += 1
        counts['binary_outputs'] += len(got_binary)
        counts['all_topology_outputs'] += len(got_all)
        if not reference_all:
            counts['infeasible_instances'] += 1
        for key, value in stats.items():
            if key != 'max_code_depth':
                total_stats[key] += value
        counts['max_code_depth'] = max(counts['max_code_depth'], stats['max_code_depth'])
    report = dict(counts)
    report['prefix_counters'] = dict(total_stats)
    report['comparison'] = 'exact sets and duplicate-free outputs match independent leaf-insertion enumeration'
    report['status'] = 'pass'
    return report


if __name__ == '__main__':
    print(json.dumps(verify(), indent=2, sort_keys=True))
