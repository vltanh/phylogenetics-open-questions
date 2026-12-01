#!/usr/bin/env python3
"""Exhaustive independent grammar enumeration; this does not compile Lean."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from solver import (Incompatible, counts, fork, gall, leafset, recognize,
                    relation_of, reticulations, sample, unique)


@cache
def partitions(taxa):
    if not taxa:
        return ((),)
    a, *rest = taxa
    result = []
    for p in partitions(tuple(rest)):
        result.append(((a,),) + p)
        for i in range(len(p)):
            result.append(tuple(sorted(p[:i] + (tuple(sorted((a,) + p[i])),) + p[i+1:])))
    return tuple(result)


@cache
def networks(taxa):
    """Generate standard root-decomposition codes without using the fast DP."""
    if len(taxa) == 1:
        return (("L", taxa[0]),)
    result = set()
    for k in range(1, len(taxa)):
        for high in combinations(taxa, k):
            low = tuple(sorted(set(taxa) - set(high)))
            if min(taxa) in high:
                result.update(fork(a, b) for a, b in product(networks(high), networks(low)))
            for partition in partitions(high):
                for children in product(*(networks(c) for c in partition)):
                    for ordered in permutations(children):
                        for split in range(len(ordered) + 1):
                            result.update(gall(ordered[:split], ordered[split:], bottom)
                                          for bottom in networks(low))
    return tuple(sorted(result))


def network_reticulations(n):
    if n[0] == "L":
        return 0
    if n[0] == "T":
        return network_reticulations(n[1]) + network_reticulations(n[2])
    return 1 + network_reticulations(n[3]) + sum(network_reticulations(c) for c in n[1]+n[2])


def run():
    rows = []
    expected = [1, 3, 36, 723, 20280]
    rng = random.Random(17012017)
    for n in range(1, 6):
        taxa = tuple(range(n))
        all_networks = networks(taxa)
        fibers = Counter(relation_of(x) for x in all_networks)
        assert len(all_networks) == expected[n-1]
        for relation, actual in fibers.items():
            profile = recognize(taxa, relation)
            assert counts(profile)[0] == actual
            assert unique(profile) == (actual == 1)
            draw = sample(profile, rng)
            assert relation_of(draw) == relation
            assert network_reticulations(draw) == reticulations(profile)
        assert all(network_reticulations(x) == reticulations(recognize(taxa, relation_of(x)))
                   for x in all_networks)
        if n <= 4:
            pairs = list(combinations(taxa, 2))
            recognized = set()
            for word in product(range(3), repeat=len(pairs)):
                relation = frozenset((a, b) if state == 1 else (b, a)
                                     for (a, b), state in zip(pairs, word) if state)
                try:
                    recognize(taxa, relation)
                    recognized.add(relation)
                except Incompatible:
                    pass
            assert recognized == set(fibers)
        rows.append({"taxa": n, "networks": len(all_networks), "profiles": len(fibers),
                     "max_fiber": max(fibers.values())})
    print(json.dumps({"status": "passed", "enumeration": rows}, indent=2))


if __name__ == "__main__":
    run()
