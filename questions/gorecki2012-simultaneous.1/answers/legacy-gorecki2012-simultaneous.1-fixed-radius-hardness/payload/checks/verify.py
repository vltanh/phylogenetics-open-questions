#!/usr/bin/env python3
"""Independent finite validation of the graph-based amplification reduction."""
from fractions import Fraction
from pathlib import Path
import json
import random

from solver import (GraphTree, addresses, amplify, leaf_labels, lcp,
                    reduction_parameters, rooted_counts, rooted_score, rooted_trees)


def random_gene(rng, size, species):
    trees = [rng.randrange(species) for _ in range(size)]
    while len(trees) > 1:
        i = rng.randrange(len(trees)); a = trees.pop(i)
        j = rng.randrange(len(trees)); b = trees.pop(j)
        trees.append((a, b))
    return trees[0]


def main():
    rng = random.Random(20120625)
    counts = {"root_lock_instances": 0, "literal_edge_rootings": 0,
              "nni_neighbor_comparisons": 0, "radius_two_states": 0,
              "threshold_decoding_cases": 0, "full_reduction_checks": 0}
    weights = [(1, 1), (2, 1), (1, 5), (0, 1), (1, 0), (0, 0),
               (Fraction(2, 3), Fraction(7, 5))]
    for s in range(2, 6):
        species_trees = rooted_trees(tuple(range(s)))
        genes = [random_gene(rng, rng.randrange(2, 7), s) for _ in range(8)]
        genes += list(rooted_trees(tuple(range(s))))[:6]
        for species in species_trees[::max(1, len(species_trees)//8)]:
            a = addresses(species)
            h = max(map(len, a.values()))
            for gene in genes:
                for copies in [2, 3, 4]:
                    graph = GraphTree.from_rooted(amplify(gene, copies))
                    rootings = graph.rootings()
                    counts['literal_edge_rootings'] += len(rootings)
                    for d, l in weights:
                        expected = copies * rooted_score(gene, a, d, l) + (copies-1)*d
                        actual = min(rooted_score(t, a, d, l) for t in rootings)
                        assert actual == expected, (species, gene, copies, d, l, actual, expected)
                        counts['root_lock_instances'] += 1
                # Original, unamplified graph: all rootings, all NNI neighbors.
                if len(leaf_labels(gene)) >= 3:
                    graph = GraphTree.from_rooted(gene)
                    for q in graph.neighbors():
                        for d, l in [(1, 1), (2, 1), (0, 1), (1, 0)]:
                            difference = abs(graph.score(a, d, l) - q.score(a, d, l))
                            assert difference <= 3*(d+2*l*h)
                            counts['nni_neighbor_comparisons'] += 1
    for species in rooted_trees((0, 1, 2)):
        a = addresses(species)
        for gene in [((0, 1), (0, 2)), (0, (1, (2, 0)))]:
            graph = GraphTree.from_rooted(gene)
            base = graph.score(a)
            for q in graph.ball(2):
                assert abs(q.score(a)-base) <= 2*3*(2*3-1)
                counts['radius_two_states'] += 1
    # The entire reduction, with R selected from the proved uniform bound.
    p = reduction_parameters(3, 1, 1)
    gene = ((0, 1), 2)
    graph = GraphTree.from_rooted(amplify(gene, p['R']))
    ball = graph.ball(1)
    for species in rooted_trees((0, 1, 2)):
        a = addresses(species)
        old = rooted_score(gene, a)
        corrected = min(t.score(a) for t in ball)
        assert p['R']*old+p['A']-p['E'] <= corrected <= p['R']*old+p['A']
        assert -(-(corrected-p['A'])//p['R']) == old
        counts['full_reduction_checks'] += 1
    for s in range(2, 9):
        for pcount in range(1, 5):
            for k in range(4):
                p = reduction_parameters(s, pcount, k)
                for old in range(8):
                    for error in range(p['E']+1):
                        corrected = p['R']*old+p['A']-error
                        assert -(-(corrected-p['A'])//p['R']) == old
                        for threshold in [old-1, old, old+1]:
                            assert (old <= threshold) == (corrected <= p['R']*threshold+p['A'])
                        counts['threshold_decoding_cases'] += 1
    report = {"status": "passed", "seed": 20120625, **counts,
              "scope": "Finite graph checks; not a formal Python refinement or a complexity proof."}
    (Path(__file__).parent/'results.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
