#!/usr/bin/env python3
"""Independent graph, topology-extraction, score, and Newick integration checks.

No Lean compilation or stochastic simulation is performed. Exhaustive graph
checks cover all 1,065 labeled unrooted trees on five through seven taxa; the
vertex-cover characterization is checked for every quintet family on five/six
taxa. Exact rational perturbations test all 105 population signatures.
"""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from root_margin import (Tree, canonical, component_taxa, load_tables, local_score,
                         outcome, read_newick, root_from_genes, rooted_view, witness_quintets)


def all_unrooted(n):
    if n == 3:
        yield Tree({0: {3}, 1: {3}, 2: {3}, 3: {0, 1, 2}},
                   {0: '0', 1: '1', 2: '2'})
        return
    for old in all_unrooted(n-1):
        internal = max(old.adjacency)+1
        leaf = internal+1
        for a, b in old.edges():
            adjacency = {v: set(ns) for v, ns in old.adjacency.items()}
            adjacency[a].remove(b)
            adjacency[b].remove(a)
            adjacency[a].add(internal)
            adjacency[b].add(internal)
            adjacency[internal] = {a, b, leaf}
            adjacency[leaf] = {internal}
            yield Tree(adjacency, old.labels | {leaf: str(n-1)})


def cherries_from_rooted(tree):
    """Independent split definition; does not prune/suppress a graph."""
    splits = set()
    universe = frozenset(range(5))

    def visit(t):
        if isinstance(t, int):
            leaves = frozenset([t])
        else:
            leaves = visit(t[0]) | visit(t[1])
        if len(leaves) == 2:
            splits.add(leaves)
        if len(leaves) == 3:
            splits.add(universe-leaves)
        return leaves

    assert visit(tree) == universe
    assert len(splits) == 2
    return frozenset(splits)


def graph_checks(lookup, topology_index):
    tree_counts, family_count, extraction_count = {}, 0, 0
    observed_topologies = set()
    for n in range(5, 8):
        count = 0
        for tree in all_unrooted(n):
            count += 1
            tree.validate()
            quintets = list(combinations(sorted(tree.taxa), 5))
            edges = tree.edges()
            internal = [v for v in tree.adjacency if v not in tree.labels]
            components = {v: [component_taxa(tree, w, v) for w in tree.adjacency[v]]
                          for v in internal}
            hit_masks = {v: 0 for v in internal}
            views = [[] for edge in edges]
            for qid, q in enumerate(quintets):
                hit = [v for v in internal if all(set(q) & c for c in components[v])]
                assert len(hit) == 3  # Exactly the three branch vertices of a five-tip restriction.
                for v in hit:
                    hit_masks[v] |= 1 << qid
                observed = outcome(tree, q, topology_index)
                if n == 5:
                    observed_topologies.add(observed)
                for eid, edge in enumerate(edges):
                    rooted = rooted_view(tree, edge, q)
                    views[eid].append(lookup[rooted])
                    assert topology_index[cherries_from_rooted(rooted)] == observed
                    extraction_count += 1
            selected = witness_quintets(tree)
            assert len(selected) <= n-2
            selected_ids = [quintets.index(q) for q in selected]
            selected_views = [tuple(row[q] for q in selected_ids) for row in views]
            assert len(set(selected_views)) == len(edges)
            assert 3*len(selected) >= n-2
            if n <= 6:
                differences = [sum(1 << q for q in range(len(quintets)) if a[q] != b[q])
                               for a, b in combinations(views, 2)]
                for family in range(1 << len(quintets)):
                    covered = all(family & mask for mask in hit_masks.values())
                    identified = all(family & mask for mask in differences)
                    assert covered == identified
                    family_count += 1
        tree_counts[str(n)] = count
    assert tree_counts == {'5': 15, '6': 105, '7': 945}
    assert observed_topologies == set(range(15))
    return {'labeled_unrooted_trees': tree_counts,
            'all_families_tested_5_and_6_taxa': family_count,
            'rooted_vs_unrooted_extractions': extraction_count}


def score_checks(records):
    comparisons = 0
    for true_id, record in enumerate(records):
        groups = record['classes']
        graph = {c: set() for c in set(groups)}
        for i, j in record['greater_pairs']:
            graph[groups[i]].add(groups[j])

        def height(c):
            return max([0] + [1+height(child) for child in graph[c]])

        weights = [1+height(c) for c in groups]
        p = [Fraction(w, sum(weights)) for w in weights]
        gap = min(p[i]-p[j] for i, j in record['greater_pairs'])
        radius = gap/5
        # Zero-sum perturbation: the first seven pairs shift by opposite extremes.
        perturbation = [radius if (i+true_id) % 2 else -radius for i in range(14)] + [Fraction(0)]
        frequencies = [a+b for a, b in zip(p, perturbation)]
        assert sum(frequencies) == 1 and min(frequencies) >= 0
        assert local_score(record, frequencies, gap) <= 2*radius
        for false_id, false in enumerate(records):
            if false_id != true_id:
                assert local_score(false, frequencies, gap) >= 3*radius
                comparisons += 1
    assert comparisons == 10920
    return {'rational_population_signatures': len(records), 'wrong_score_comparisons': comparisons}


def newick_checks():
    species = read_newick("(('a a':.2,'b''b':.3)91:1,c:2,(d:1,e:2):3)[x];")[0]
    equivalent = read_newick("(((d,e),c),('a a','b''b'));\n('a a', 'b''b', (c,(d,e))); ")
    result = root_from_genes(species, equivalent, .1)
    assert result['loci'] == 2 and result['quintet_count'] == 1
    assert result['counts_in_adr_order'][0][0] == 2
    assert len(result['candidate_scores']) == 7
    assert result['calibration'] == 'vanishing' and result['effective_delta'] == .1/9
    fixed = root_from_genes(species, equivalent, .1, 'fixed')
    assert fixed['effective_delta'] == .1 and fixed['margin'] < result['margin']
    reconstructed = read_newick(result['rooted_topology_newick'])[0]
    assert reconstructed.taxa == species.taxa
    _, _, topology_index = load_tables()
    q = tuple(sorted(species.taxa))
    assert outcome(reconstructed, q, topology_index) == outcome(species, q, topology_index)
    failures = ["((a,b),c,d,e);", "((a,b),c,(d,a));", "((a,b),c,(d,e))",
                "((a:-1,b),c,(d,e));", "((a,b),c,(d,'e));"]
    for text in failures:
        try:
            read_newick(text)
        except ValueError:
            pass
        else:
            raise AssertionError(f'Malformed or unsupported tree was accepted: {text}')
    mismatched = read_newick("((a,b),c,(d,e));")
    for genes, delta in (([], .1), (equivalent, 0), (mismatched, .1)):
        try:
            root_from_genes(species, genes, delta)
        except ValueError:
            pass
        else:
            raise AssertionError('Invalid analysis input was accepted.')
    return {'newick_equivalent_encodings': 3, 'invalid_input_rejections': len(failures)+3,
            'rooted_newick_roundtrips': 1, 'confidence_calibrations': 2}


def main():
    records, lookup, topology_index = load_tables()
    results = {'status': 'passed', 'lean_compiled': False,
               'graph': graph_checks(lookup, topology_index),
               'score': score_checks(records), 'newick': newick_checks()}
    output = json.dumps(results, indent=2) + '\n'
    Path(__file__).with_name('root_margin_results.json').write_text(output)
    print(output, end='')


if __name__ == '__main__':
    main()
