#!/usr/bin/env python3
"""Exact common-weight triplet pooling for binary sequence alignments.

The default all_individuals mode equals the literal composite table obtained
from every choice of one individual per species, without enumerating choices.
equal_locus instead gives every locus equal total weight. Neither treats the
individual choices as independent statistical observations.
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
import json


def normalize(values):
    total = sum(values, F(0))
    if total <= 0:
        raise ValueError("weights need positive total mass")
    return [F(x, total) for x in values]


def total_variation(p, q):
    return sum((abs(x-y) for x, y in zip(p, q)), F(0)) / 2


def pair_profiles(counts, lengths):
    return {pair: normalize([lengths[l]*counts[pair[0]][l]*counts[pair[1]][l]
                             for l in range(len(lengths))])
            for pair in combinations(sorted(counts), 2)}


def counts_are_separable(counts):
    """Exact positive rank-one check; arbitrary species and locus counts."""
    species = sorted(counts)
    if not species or not counts[species[0]]:
        raise ValueError("nonempty species and locus sets are required")
    a = species[0]
    for b in species:
        for l in range(len(counts[a])):
            if counts[b][l]*counts[a][0] != counts[b][0]*counts[a][l]:
                return False
    return True


def tensor_column(x, y, z, alphabet=("0", "1")):
    """Three histogram counts multiply to the number of literal triples."""
    cx, cy, cz = Counter(x), Counter(y), Counter(z)
    return {(a,b,c): cx[a]*cy[b]*cz[c] for a,b,c in product(alphabet, repeat=3)}


def build(taxa, triples):
    """Classical Aho BUILD; report incompatible input instead of guessing."""
    taxa = tuple(sorted(taxa))
    if len(taxa) == 1:
        return taxa[0]
    taxa_set = set(taxa)
    adjacent = {a:set() for a in taxa}
    for a,b,c in triples:
        if {a,b,c} <= taxa_set:
            adjacent[a].add(b)
            adjacent[b].add(a)
    components = []
    unseen = set(taxa)
    while unseen:
        todo = [min(unseen)]
        part = set()
        while todo:
            a = todo.pop()
            if a in part:
                continue
            part.add(a)
            todo.extend(adjacent[a]-part)
        unseen -= part
        components.append(part)
    if len(components) == 1:
        return {"incompatible": list(taxa)}
    return {"children": [build(part, triples) for part in components]}


def analyse(data, mode="all_individuals"):
    loci = data["loci"]
    if not loci:
        raise ValueError("at least one locus is required")
    species = sorted(loci[0]["sequences"])
    if len(species) < 3:
        raise ValueError("at least three species are required")
    counts = {a:[] for a in species}
    lengths = []
    columns = []
    for locus in loci:
        seq = locus["sequences"]
        if set(seq) != set(species) or any(not seq[a] for a in species):
            raise ValueError("every species needs a sampled sequence at every locus")
        length_set = {len(row) for a in species for row in seq[a]}
        if len(length_set) != 1 or 0 in length_set:
            raise ValueError("each locus must be a nonempty complete alignment")
        if any(set(row)-{"0","1"} for a in species for row in seq[a]):
            raise ValueError("the reference topology decoder supports binary CFN data")
        length = length_set.pop()
        lengths.append(length)
        for a in species:
            counts[a].append(len(seq[a]))
        columns.append([{a:Counter(row[s] for row in seq[a]) for a in species}
                        for s in range(length)])

    profiles = pair_profiles(counts, lengths)
    raw_distances = {}
    for pair, weights in profiles.items():
        a,b = pair
        local = []
        for l, cols in enumerate(columns):
            disagreements = sum(col[a]["0"]*col[b]["1"] + col[a]["1"]*col[b]["0"]
                                for col in cols)
            local.append(F(disagreements, lengths[l]*counts[a][l]*counts[b][l]))
        raw_distances[pair] = sum((w*x for w,x in zip(weights,local)), F(0))

    records = []
    resolved = []
    for triple in combinations(species, 3):
        a,b,c = triple
        if mode == "all_individuals":
            weights = normalize([lengths[l]*counts[a][l]*counts[b][l]*counts[c][l]
                                 for l in range(len(loci))])
        elif mode == "equal_locus":
            weights = [F(1,len(loci))]*len(loci)
        else:
            raise ValueError("mode must be all_individuals or equal_locus")
        table = {word:F(0) for word in product("01", repeat=3)}
        for l,cols in enumerate(columns):
            scale = weights[l]/(lengths[l]*counts[a][l]*counts[b][l]*counts[c][l])
            for col in cols:
                for word in table:
                    table[word] += scale*col[a][word[0]]*col[b][word[1]]*col[c][word[2]]
        assert sum(table.values()) == 1
        local_pairs = ((a,b,c),(a,c,b),(b,c,a))
        pair_distances = [sum((v for word,v in table.items() if word[i] != word[j]),F(0))
                          for i,j in ((0,1),(0,2),(1,2))]
        smallest = min(pair_distances)
        winners = [i for i,d in enumerate(pair_distances) if d == smallest]
        selected = local_pairs[winners[0]] if len(winners) == 1 else None
        if selected:
            resolved.append(selected)
        within_profiles = [profiles[tuple(sorted(pair[:2]))] for pair in local_pairs]
        records.append({
            "species": triple,
            "shared_locus_weights": weights,
            "site_patterns": {"".join(k):v for k,v in table.items()},
            "pair_distances": {"|".join(pair[:2]):d for pair,d in zip(local_pairs,pair_distances)},
            "closest_pair_triple": selected,
            "raw_max_weight_TV": max(total_variation(p,q) for p,q in combinations(within_profiles,2)),
        })
    return {
        "mode": mode,
        "sample_counts_are_separable": counts_are_separable(counts),
        "raw_pair_profiles": {"|".join(k):v for k,v in profiles.items()},
        "raw_pair_distances": {"|".join(k):v for k,v in raw_distances.items()},
        "triples": records,
        "classical_BUILD_result": build(species, resolved),
        "scope": "Exact pooled tables and closest-pair CFN triples; BUILD flags incompatible input. "
                 "No finite-sample independence among individuals or guaranteed finite-data topology is assumed.",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input")
    parser.add_argument("--mode", choices=("all_individuals","equal_locus"), default="all_individuals")
    args = parser.parse_args()
    with open(args.input) as stream:
        data = json.load(stream)
    print(json.dumps(analyse(data,args.mode), indent=2, default=str))


if __name__ == "__main__":
    main()
