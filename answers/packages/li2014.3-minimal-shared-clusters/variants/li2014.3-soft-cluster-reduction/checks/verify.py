#!/usr/bin/env python3
"""Independent exhaustive set/hierarchy checks; no Lean invocation occurs."""

import itertools
import json
from functools import lru_cache
from random import Random

from solve import close, minimal_clusters, pair_candidates, reduce_greedily


def compatible(a, b):
    """Independent compatibility predicate: the intersection is empty or an operand."""
    return (a & b) in (0, a, b)


def subsets(mask):
    result = []
    s = mask
    while True:
        result.append(s)
        if s == 0:
            return result
        s = (s - 1) & mask


def partitions(mask):
    """All unordered set partitions, by the block containing the least element."""
    if mask == 0:
        yield ()
        return
    bit = mask & -mask
    rest = mask ^ bit
    for s in subsets(rest):
        first = bit | s
        for tail in partitions(mask ^ first):
            yield (first,) + tail


@lru_cache(None)
def all_hierarchies(mask):
    """Independent enumeration of all literal rooted multifurcating trees."""
    if mask.bit_count() == 1:
        return (frozenset([mask]),)
    output = set()
    for parts in partitions(mask):
        if len(parts) < 2:
            continue
        for children in itertools.product(*(all_hierarchies(p) for p in parts)):
            output.add(frozenset([mask]).union(*children))
    return tuple(sorted(output, key=lambda h: (len(h), sorted(h))))


def sibling_unions(hierarchy):
    result = set(hierarchy) | {0}
    for parent in hierarchy:
        below = [c for c in hierarchy if c != parent and not (c & ~parent)]
        children = [c for c in below if not any(c != d and not (c & ~d) for d in below)]
        for flags in itertools.product([False, True], repeat=len(children)):
            union = 0
            for c, use in zip(children, flags):
                if use:
                    union |= c
            result.add(union)
    return result


def stable_family(n, family):
    return [a for a in range(1 << n) if all(compatible(a, c) for c in family)]


def quotient_maps(n, selected):
    """Literal star-plus-outside quotient, independently of solve.py's block code."""
    outside = [i for i in range(n) if not selected & (1 << i)]

    def image(cluster):
        answer = int(bool(cluster & selected))
        for position, old in enumerate(outside, 1):
            if cluster & (1 << old):
                answer |= 1 << position
        return answer

    def preimage(cluster):
        answer = selected if cluster & 1 else 0
        for position, old in enumerate(outside, 1):
            if cluster & (1 << position):
                answer |= 1 << old
        return answer

    return len(outside) + 1, image, preimage


def brute_minimal(stable):
    nontrivial = [a for a in stable if a.bit_count() >= 2]
    return [a for a in nontrivial
            if not any(b != a and not (b & ~a) for b in nontrivial)]


@lru_cache(None)
def all_greedy_lengths(n, family):
    """Enumerate every minimal choice at every stage, without pair-closure code."""
    if n == 1:
        return frozenset([0])
    lengths = set()
    for selected in brute_minimal(stable_family(n, family)):
        qn, image, _ = quotient_maps(n, selected)
        qfamily = tuple(sorted({image(c) for c in family}))
        lengths.update(k + 1 for k in all_greedy_lengths(qn, qfamily))
    return frozenset(lengths)


def check_quotients(n, family):
    stable = set(stable_family(n, family))
    trees = all_hierarchies((1 << n) - 1)
    admissible = [h for h in trees if h <= stable]
    cases = 0
    for selected in brute_minimal(stable):
        cases += 1
        qn, image, preimage = quotient_maps(n, selected)
        qfamily = {image(c) for c in family}
        qstable = set(stable_family(qn, qfamily))
        qtrees = set(all_hierarchies((1 << qn) - 1))
        assert qn + selected.bit_count() == n + 1 and qn < n
        for b in range(1 << qn):
            assert image(preimage(b)) == b
            assert (b in qstable) == (preimage(b) in stable)
        for h in trees:
            if all(compatible(selected, c) for c in h):
                assert frozenset(image(c) for c in h) in qtrees
        for h in admissible:
            if selected in h:
                projected = frozenset(image(c) for c in h)
                assert projected in qtrees and projected <= qstable
                assert len(h) == len(projected) + selected.bit_count()
        leaves = {1 << i for i in range(n) if selected & (1 << i)}
        for qh in qtrees:
            if qh <= qstable:
                lifted = frozenset(preimage(c) for c in qh) | leaves
                assert lifted in trees and lifted <= stable and selected in lifted
                assert len(lifted) == len(qh) + selected.bit_count()
        if selected.bit_count() >= 3:
            assert all(compatible(selected, b) for b in stable)
    return cases


def check_family(n, family, all_seeds=True):
    stable = stable_family(n, family)
    universe = (1 << n) - 1
    seed_masks = range(1 << n) if all_seeds else [a | b for a, b in itertools.combinations([1 << i for i in range(n)], 2)]
    for seed in seed_masks:
        expected = universe
        for candidate in stable:
            if not (seed & ~candidate):
                expected &= candidate
        result, certificate = close(n, family, seed, certificate=True)
        assert result == expected
        assert close(n, list(reversed(family)), seed) == result
        assert close(n, family, result) == result
        current = seed
        for step in certificate["trace"]:
            assert step["before"] == current and step["input"] in family
            assert not compatible(current, step["input"])
            assert step["after"] == current | step["input"]
            assert step["after"].bit_count() > current.bit_count()
            current = step["after"]
        assert current == result
        m = len(set(family))
        assert certificate["membership_updates"] <= m * n
        assert certificate["compatibility_tests"] <= m * (n + 1)
        assert certificate["queue_pops"] <= m
    nontrivial = [a for a in stable if a.bit_count() >= 2]
    expected_minimal = {a for a in nontrivial if not any(b != a and not (b & ~a) for b in nontrivial)}
    assert set(minimal_clusters(n, family)) == expected_minimal
    if n >= 2:
        assert pair_candidates(n, family)[0].bit_count() == min(a.bit_count() for a in nontrivial)
    return len(list(seed_masks))


def check_greedy(n, family):
    stable = set(stable_family(n, family))
    optimum = max(len(h) - n for h in all_hierarchies((1 << n) - 1) if h <= stable)
    sequence = reduce_greedily(n, family)
    assert len(sequence) == optimum
    assert all(a in stable for a in sequence)
    assert all(compatible(a, b) for a, b in itertools.combinations(sequence, 2))
    assert all_greedy_lengths(n, tuple(sorted(set(family)))) == frozenset([optimum])


def verify():
    family_cases = closure_cases = greedy_cases = hierarchy_cases = profile_cases = 0
    quotient_cases = 0
    for n in range(1, 5):
        universe = (1 << n) - 1
        relevant = [a for a in range(1 << n) if 2 <= a.bit_count() < n]
        for flags in itertools.product([False, True], repeat=len(relevant)):
            family = [a for a, use in zip(relevant, flags) if use]
            closure_cases += check_family(n, family)
            family_cases += 1
            check_greedy(n, family)
            greedy_cases += 1
            quotient_cases += check_quotients(n, family)
    for n in range(1, 6):
        for hierarchy in all_hierarchies((1 << n) - 1):
            assert set(stable_family(n, hierarchy)) == sibling_unions(hierarchy)
            hierarchy_cases += 1
    for n in range(2, 5):
        trees = all_hierarchies((1 << n) - 1)
        for left in trees:
            for right in trees:
                family = list(left | right)
                brute_soft = sibling_unions(left) & sibling_unions(right)
                assert set(stable_family(n, family)) == brute_soft
                check_family(n, family, all_seeds=False)
                check_greedy(n, family)
                profile_cases += 1
    rng = Random(201403)
    for n, count in [(5, 200), (6, 60), (7, 30)]:
        for _ in range(count):
            family = [a for a in range(1 << n) if rng.randrange(8) == 0]
            closure_cases += check_family(n, family, all_seeds=False)
            family_cases += 1
            if n <= 5:
                check_greedy(n, family)
                greedy_cases += 1
    return {"status": "passed", "arbitrary_cluster_families": family_cases,
            "seed_closure_checks": closure_cases,
            "literal_tree_hierarchies": hierarchy_cases,
            "complete_two_tree_profiles": profile_cases,
            "greedy_vs_exhaustive_maximum_hierarchies": greedy_cases + profile_cases,
            "all_minimal_choice_lengths_checked": greedy_cases + profile_cases,
            "literal_minimal_cluster_quotient_cases": quotient_cases,
            "maximum_tested_taxa": 7,
            "scope": "finite checks supplement proofs for arbitrary finite taxa and any number of input trees",
            "lean_compilation": "not run", "comparator": "not run", "nanoda": "not run"}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
