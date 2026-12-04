#!/usr/bin/env python3
"""Optional differential check against pinned RealLCA with NetworkX installed.

Add the original checkout to PYTHONPATH. The functions under test are in
helper_functions.py at 583228a8185e7207f682020f91cf892a3b35330.
"""
from collections import defaultdict
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import sys

from helper_functions import get_Fcl_R

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from rf_closure import closure


def relation_map(relation):
    by_start = defaultdict(set)
    for p,q in relation:
        by_start[p].add(q)
    return dict(by_start)


rng = Random(583228)
for n in (3,4,5):
    labels = tuple(range(n))
    pairs = tuple(combinations_with_replacement(labels,2))
    candidates = tuple(product(pairs,pairs))
    for _ in range(25):
        required = set(rng.sample(candidates,rng.randrange(18)))
        forbidden = set(rng.sample(candidates,rng.randrange(18)))
        external = get_Fcl_R(relation_map(required),relation_map(forbidden),set(labels))
        support,_,_,outgoing,_ = closure(labels, required, forbidden)
        direct = {p:{support[j] for j in outgoing[i]} for i,p in enumerate(support)}
        assert external == direct
print('PASS: 75 exact differential closures against pinned RealLCA.')
