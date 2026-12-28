#!/usr/bin/env python3
"""Compare with RealLCA at 583228a8185e7207f682020f91cf892a3b510c1f.

Add the pinned source and NetworkX 3.4.2 to PYTHONPATH.
"""
from collections import defaultdict
from hashlib import sha256
from itertools import combinations_with_replacement, product
from pathlib import Path
from random import Random
import sys

import helper_functions as native
import lca_types
import networkx

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from rf_closure import closure, realize

SOURCE_HASHES = {
    native: 'f57387d164e65ddce320b2d2fd1c15e64652158f78f2b1a31e6846f78bae3285',
    lca_types: 'e48ae4d6034207092abe37ff70fdd4ab145beac5ce72d818ff4d28cdcc13157d',
}


def relation_map(relation):
    by_start = defaultdict(set)
    for p, q in relation:
        by_start[p].add(q)
    return dict(by_start)


def compare(labels, required, forbidden):
    native_required = relation_map(required)
    native_forbidden = relation_map(forbidden)
    asymmetric = native.is_transitive_closure_asymmetric(native_required)
    for variant in ('strict-forbidden', 'weak-forbidden', 'defined-forbidden'):
        seed = required
        native_seed = native_required
        if variant == 'defined-forbidden':
            native_seed = native.get_R_lca(native_required, native_forbidden)
            seed = {(p, q) for p, row in native_seed.items() for q in row}
        weak = variant == 'weak-forbidden'
        flags = set() if weak else forbidden
        external = native.get_Fcl_R(native_seed, relation_map(flags), set(labels))
        support, _, _, outgoing, _ = closure(labels, seed, flags)
        direct = {p: {support[j] for j in outgoing[i]} for i, p in enumerate(support)}
        assert external == direct
        accepted = native.Y1(external)[0] and native.X2_resp_Y2(native_seed, external)[0]
        if weak:
            accepted = accepted and native.is_intersection_F_with_cl_R_empty(
                native_forbidden, external)
        for strict in (False, True):
            expected = accepted and (asymmetric or not strict)
            actual = realize(labels, required, forbidden, variant, strict_required=strict)
            assert (actual is not None) == expected


def main():
    for module, digest in SOURCE_HASHES.items():
        assert sha256(Path(module.__file__).read_bytes()).hexdigest() == digest, module.__file__
    assert networkx.__version__ == '3.4.2'
    rng = Random(583228)
    for n in (3, 4, 5):
        labels = tuple(range(n))
        pairs = tuple(combinations_with_replacement(labels, 2))
        candidates = tuple(product(pairs, pairs))
        for _ in range(25):
            required = set(rng.sample(candidates, rng.randrange(18)))
            forbidden = set(rng.sample(candidates, rng.randrange(18)))
            compare(labels, required, forbidden)
        compare(labels, set(), {((0, 1), (0, 1))})
        compare(labels, {((0, 0), (0, 1))}, {((0, 0), (0, 1))})
        compare(labels, {((0, 0), (0, 1))}, {((1, 1), (0, 2))})
    print('PASS: exact closure, ordinary and strict-required decisions in all RealLCA variants.')


if __name__ == '__main__':
    main()
