"""Exact capped searches and reweighting comparisons on actual CFN trees."""
from fractions import Fraction
from itertools import product
from math import prod
from random import Random

from ratchet import Search, power_bound, weight_score

DENOMINATOR = 16
QUARTETS = (((0, 4), (1, 4), (2, 5), (3, 5), (4, 5)),
            ((0, 4), (2, 4), (1, 5), (3, 5), (4, 5)),
            ((0, 4), (3, 4), (1, 5), (2, 5), (4, 5)))


def five_taxon():
    for quartet in QUARTETS:
        tree = tuple((a + (a >= 4), b + 1) for a, b in quartet)
        for i, (a, b) in enumerate(tree):
            yield tree[:i] + tree[i+1:] + ((a, 7), (b, 7), (4, 7))


def splits(tree, n):
    reachable = set()
    for a, b in tree:
        if a < n or b < n:
            continue
        seen = {a, b}
        side = {a}
        todo = [a]
        while todo:
            node = todo.pop()
            for x, y in tree:
                neighbor = y if node == x else x if node == y else None
                if neighbor is not None and neighbor not in seen:
                    side.add(neighbor)
                    seen.add(neighbor)
                    todo.append(neighbor)
        leaves = frozenset(i for i in side if i < n)
        reachable.add(min(tuple(sorted(leaves)), tuple(i for i in range(n) if i not in leaves)))
    return reachable


def likelihood_rows(tree, n, domain):
    states = [tuple((0, *p)) for p in product(range(2), repeat=n-1)]
    switch_masks = []
    for pattern in states:
        extensions = (pattern + a for a in product(range(2), repeat=n-2))
        switch_masks.append([tuple(s[a] != s[b] for a, b in tree) for s in extensions])
    for flips in product(domain, repeat=len(tree)):
        yield tuple(sum(prod(p if changed else DENOMINATOR - p
                             for changed, p in zip(mask, flips))
                        for mask in extensions) for extensions in switch_masks)


def direct_phase(adjacent, vectors, start, weights, cap):
    for _ in range(cap):
        candidates = sorted((start, *adjacent[start]))
        scores = {t: max(prod(p ** weight for p, weight in zip(row, weights))
                         for row in vectors[t]) for t in candidates}
        winner = max(candidates, key=scores.__getitem__)
        if scores[winner] <= scores[start]:
            break
        start = winner
    return start


def verify_trials(trees, taxa, domain, replicates, cycles, random):
    keys = [splits(tree, taxa) for tree in trees]
    assert len(set(map(frozenset, keys))) == len(trees)
    adjacent = [tuple(j for j, y in enumerate(keys) if len(x-y) == 1) for x in keys]
    assert all(len(neighbors) == 2 * (taxa - 3) for neighbors in adjacent)
    vectors = [tuple(likelihood_rows(tree, taxa, domain)) for tree in trees]
    denom = 2 * DENOMINATOR ** len(trees[0])
    assert all(2 * sum(row) == denom for rows in vectors for row in rows)
    # Each site probability is multi-affine in the independent edge flips.
    corners = [tuple(likelihood_rows(tree, taxa, (min(domain), max(domain)))) for tree in trees]
    caps = [tuple(max(col) for col in zip(*rows)) for rows in corners]
    assert all(value <= cap for rows, upper in zip(vectors, caps)
               for row in rows for value, cap in zip(row, upper))
    totals = [0, 0, 0, 0, 0]
    steps = transfers = reversals = 0
    for rep in range(replicates):
        weights = [random.randrange(1, 5) for _ in caps[0]]
        if rep % 2:
            weights[0] += 10
            weights[3] += 20
        weights = tuple(weights)
        bare = Search(adjacent, vectors, caps, screen=False, reuse=False)
        memo = Search(adjacent, vectors, caps, screen=False)
        fast = Search(adjacent, vectors, caps)
        start = random.randrange(len(trees))
        baseline = [max((weight_score(weights, row), row) for row in rows) for rows in vectors]
        for _ in range(cycles):
            target = list(weights)
            target[random.randrange(len(weights))] += random.choice((1, 1, 2, 5))
            target = tuple(target)
            cap = random.choice((1, 2, 4))
            for w in (target, weights):
                endpoints = [search.climb(start, w, cap) for search in (bare, memo, fast)]
                expected = direct_phase(adjacent, vectors, start, w, cap)
                assert endpoints == [expected, expected, expected]
                start = expected
                steps += 1
            frozen = [weight_score(target, row) for _, row in baseline]
            exact = [max(weight_score(target, row) for row in rows) for rows in vectors]
            reversals += max(range(len(trees)), key=frozen.__getitem__) != max(range(len(trees)), key=exact.__getitem__)
            for (old, _), optimum, cap_row in zip(baseline, exact, caps):
                bound, power = power_bound(target, cap_row, [(Fraction(1), weights, old)])
                assert optimum ** power <= bound
                transfers += 1
        for i, value in enumerate((bare.evaluations, memo.evaluations, fast.evaluations,
                                   fast.screened, fast.reused_suffixes)):
            totals[i] += value
    return steps, transfers, reversals, totals


if __name__ == "__main__":
    random = Random(2007)
    print("Literal, memoized and certified profile solves; screened and reused")
    print("Quartets", verify_trials(QUARTETS, 4, (1, 3, 6), 16, 26, random))
    print("Five leaves", verify_trials(tuple(five_taxon()), 5, (2, 5), 6, 16, random))
    assert power_bound((1, 1), (32, 32), [
        (Fraction(1, 3), (2, 1), 8 ** 3), (Fraction(1, 3), (1, 2), 8 ** 3),
    ]) == (64 ** 3, 3)
    assert power_bound((1, 1), (32, 32), [(Fraction(1, 2), (2, 1), 8 ** 3)]) == (64 ** 2 * 4, 2)
