#!/usr/bin/env python3
"""Exact checks of split-guided instances using only the standard library."""

from functools import cache
from itertools import combinations, product
from random import Random
from math import comb
from solver import stream, policy, enumerate_trees, representatives


@cache
def hierarchies(leaves):
    """Enumerate rooted binary trees by their nonsingleton descendant sets."""
    if len(leaves) == 1:
        return (frozenset(),)
    choices = []
    for size in range(1, len(leaves)):
        for tail in combinations(leaves[1:], size - 1):
            left = (leaves[0], *tail)
            right = tuple(x for x in leaves if x not in left)
            for lhs, rhs in product(hierarchies(left), hierarchies(right)):
                choices.append(lhs | rhs | {frozenset(leaves)})
    return tuple(choices)


def trees(n):
    # Suppressing the root of the ingroup and attaching reference taxon 0
    # leaves the ingroup proper clusters as the unrooted nontrivial splits.
    ingroup = tuple(range(1, n))
    return tuple(h - {frozenset(ingroup)} for h in hierarchies(ingroup))


def conflicts(splits):
    return [
        (a, b)
        for a, b in combinations(sorted(splits, key=lambda s: tuple(sorted(s))), 2)
        if a - b and b - a and a & b
    ]


def resolutions(split, support):
    left, right = split & support, support - split
    if len(left) == len(right) == 2:
        return frozenset((left, right))
    return None


def displayed(tree, support):
    choices = {resolutions(s, support) for s in tree} - {None}
    assert len(choices) == 1
    return choices.pop()


def witness(a, b):
    return frozenset((0, min(a - b), min(b - a), min(a & b)))


def prune(allowed, support, possible):
    return {split for split in allowed if resolutions(split, support) in possible | {None}}


def adaptive(allowed, truth):
    surviving = set(allowed)
    observations = {}
    while pairs := conflicts(surviving):
        a, b = pairs[0]
        support = witness(a, b)
        assert support not in observations
        answer = displayed(truth, support)
        next_set = prune(surviving, support, {answer})
        assert truth <= next_set < surviving
        surviving = next_set
        observations[support] = answer
    assert surviving == truth
    assert len(observations) <= len(allowed) - len(truth)
    return observations


def test_constrained_sets():
    rng = Random(2718)
    checked, noisy = 0, 0
    for n in range(4, 8):
        candidates = trees(n)
        assert len(candidates) == {4: 3, 5: 15, 6: 105, 7: 945}[n]
        if n <= 5:
            guide_sets = [(t,) for t in candidates] + list(combinations(candidates, 2))
        else:
            guide_sets = [tuple(rng.sample(candidates, k)) for k in (1, 2, 3, 4) for _ in range(35)]
        for guides in guide_sets:
            allowed = frozenset().union(*guides)
            feasible = [t for t in candidates if t <= allowed]
            supports = {witness(a, b) for a, b in conflicts(allowed)}
            signatures = {tuple(displayed(t, q) for q in supports) for t in feasible}
            assert len(signatures) == len(feasible)
            for truth in feasible:
                observations = adaptive(allowed, truth)
                result, pairs = stream(n, allowed, lambda q: displayed(truth, q))
                assert result == truth and len(pairs) <= len(allowed)-(n-3)
                assert [t for t in feasible if all(
                    displayed(t, q) == label for q, label in set(pairs)
                )] == [truth]
                assert [t for t in feasible if all(
                    displayed(t, q) == label for q, label in observations.items()
                )] == [truth]
                checked += 1
            if n < 6 or len(feasible) < 2:
                continue
            full = [frozenset(q) for q in combinations(range(n), 4)]
            truth = guides[0]
            labels = {q: displayed(truth, q) for q in full}
            d = min(
                sum(resolutions(a, q) is not None and resolutions(b, q) is not None
                    and resolutions(a, q) != resolutions(b, q) for q in full)
                for a, b in conflicts(allowed)
            )
            if d >= 3:
                support = rng.choice(full)
                a, b, c, d0 = sorted(support)
                replacements = {
                    frozenset((frozenset(left), support - frozenset(left)))
                    for left in ((a, b), (a, c), (a, d0))
                } - {labels[support]}
                labels[support] = rng.choice(sorted(replacements, key=lambda q: min(
                    tuple(sorted(side)) for side in q)))
                score = lambda t: sum(displayed(t, q) == label for q, label in labels.items())
                assert score(truth) > max(score(t) for t in feasible if t != truth)
                noisy += 1
    return checked, noisy


def test_sharp_examples():
    checked = 0
    for k in range(2, 6):
        taxa = frozenset(range(3 * k))
        blocks = tuple(frozenset(range(3 * i, 3 * i + 3)) for i in range(k))
        backbone = {orient(block, taxa) for block in blocks}
        for i in range(2, k - 1):
            backbone.add(orient(frozenset().union(*blocks[:i]), taxa))
        branch_choices = tuple((orient(frozenset((a, b)), taxa),
                                orient(frozenset((a, c)), taxa))
                               for a, b, c in map(sorted, blocks))
        allowed = backbone | {s for options in branch_choices for s in options}
        assert len(allowed) == len(taxa) - 3 + k
        for bits in product(range(2), repeat=k):
            truth = backbone | {opts[bit] for opts, bit in zip(branch_choices, bits)}
            assert len(truth) == len(taxa) - 3
            assert len(adaptive(allowed, truth)) == k
            for q in map(frozenset, combinations(taxa, 4)):
                for i, opts in enumerate(branch_choices):
                    opposite = (truth - {opts[bits[i]]}) | {opts[1 - bits[i]]}
                    assert (displayed(truth, q) != displayed(opposite, q)) == (blocks[i] <= q)
            checked += 1
    return checked


def orient(split, taxa):
    return taxa - split if 0 in split else split


def check_policy(n, allowed, family):
    assert family == enumerate_trees(n, allowed)
    if not family:
        return
    k = len(allowed)-(n-3)
    fixed = frozenset.intersection(*family)
    assert len(family) <= 2**k
    assert len(frozenset.union(*family)-fixed) <= 2*k
    pool = representatives(n, fixed)
    assert len(pool) <= comb(k+3, 4)
    depth, moves, states = policy(family, pool, displayed)
    all_q = set(map(frozenset, combinations(range(n), 4)))
    other, _, all_states = policy(family, all_q, displayed)
    assert states == all_states and depth == other <= k
    assert len(states) <= 3**k
    assert sum(map(len, states)) <= 4**k
    assert len({frozenset.union(*s) for s in states}) == len(states)
    for truth in family:
        state = family
        for _ in range(depth):
            if len(state) == 1:
                break
            q = moves[state]
            state = frozenset(t for t in state if displayed(t, q) == displayed(truth, q))
        assert state == {truth}


def test_policies():
    rng = Random(1544)
    for n in (4, 5, 6, 7):
        universe = trees(n)
        splits = frozenset.union(*universe)
        if n <= 5:
            pools = (frozenset(sub) for m in range(len(splits)+1) for sub in combinations(splits, m))
        else:
            pools = (frozenset.union(*rng.sample(universe, 3)) for _ in range(50))
        for allowed in pools:
            check_policy(n, allowed, frozenset(t for t in universe if t <= allowed))


def spine(k):
    blocks = [frozenset(range(a, a+3)) for a in range(3, 3*k+3, 3)]
    fixed = frozenset(blocks) | {frozenset(range(2, a)) for a in range(6, 3*k+4, 3)}
    options = [(frozenset((a, b)), frozenset((a, c))) for a, b, c in map(sorted, blocks)]
    return fixed, options


def test_spine():
    for k in (1, 2, 3, 4, 5, 6, 66, 333):
        n = 3*k+3
        fixed, options = spine(k)
        pool = fixed | {s for pair in options for s in pair}
        truth = fixed | {pair[i % 2] for i, pair in enumerate(options)}
        assert len(pool) == n-3+k and len(truth) == n-3
        tree, probes = stream(n, pool, lambda q: displayed(truth, q))
        assert tree == truth and len(probes) == len(set(probes)) == k
        if k <= 6:
            feasible = enumerate_trees(n, pool)
            depth, _, states = policy(feasible, representatives(n, fixed), displayed)
            assert len(feasible) == 2**k and depth == k
            assert len(states) == 3**k and sum(map(len, states)) == 4**k


def main():
    checked, noisy = test_constrained_sets()
    gadgets = test_sharp_examples()
    assert min(checked, noisy, gadgets) > 0
    test_policies()
    test_spine()
    print("Recovery, budget, score, corruption and minimax checks passed.")


if __name__ == "__main__":
    main()
