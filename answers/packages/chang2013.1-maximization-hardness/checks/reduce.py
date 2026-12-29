#!/usr/bin/env python3
"""Translate rooted-triplet consistency benchmarks to maximum restricted scores.

Run python3 checks/reduce.py input.json > output.json
Input format
{"threshold": 1, "triplets": [{"taxa": [0, 1, 2], "cherry": [0, 1]}]}
Threshold is optional. Repeated records remain repeated gene-tree observations.
"""
import argparse
import json
from itertools import combinations
from pathlib import Path


def reduce(data):
    source = data['triplets']
    result = []
    all_taxa = set()
    for row in source:
        triple = tuple(sorted(row['taxa']))
        if len(triple) != 3 or len(set(triple)) != 3 or any(type(x) is not int or x < 0 for x in triple):
            raise ValueError('Every taxon triple must contain three distinct nonnegative integers.')
        pair = tuple(sorted(row['cherry']))
        if len(pair) != 2 or any(type(x) is not int for x in pair) or pair not in combinations(triple, 2):
            raise ValueError('The cherry must be a two-element subset of the triple.')
        all_taxa.update(triple)
        for alternative in combinations(triple, 2):
            if alternative != pair:
                outgroup = next(x for x in triple if x not in alternative)
                result.append({'taxa': list(triple), 'cherry': list(alternative),
                               'newick': f'(({alternative[0]},{alternative[1]}),{outgroup});'})
    out = {'source_records': len(source), 'target_records': len(result),
           'taxa': sorted(all_taxa), 'triplets': result}
    if 'threshold' in data:
        k = data['threshold']
        if type(k) is not int or k < 0:
            raise ValueError('Threshold must be a nonnegative integer.')
        out['duplication_threshold'] = len(source) + k
        out['rf_threshold'] = 2 * (len(source) + k)
        out['minus_thresholds'] = dict(D=len(source) + k, L=3*(len(source) + k),
                                       DL=4*(len(source) + k), DC=9*len(source) + k,
                                       RF=2*(len(source) + k))
    return out


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input', type=Path)
    args = parser.parse_args()
    print(json.dumps(reduce(json.loads(args.input.read_text())), indent=2))
