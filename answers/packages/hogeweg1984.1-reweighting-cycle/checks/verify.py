"""Exact UPGMA, parsimony reweighting, and enumeration of every 8-leaf topology."""
from functools import cache
from itertools import combinations
from math import lcm
import json

COLUMNS = (
    "33331023", "22331311", "31032210", "22032313", "23033013",
    "13200113", "02231102", "20323303", "31212111", "33323021",
    "13330233", "31013021", "11031203", "12201301", "00302131",
    "30333313", "03313111", "10230323", "30103230",
)
N = 8
ALL = (1 << N) - 1
WEIGHT_SCALE = lcm(*range(1, N + 1))
MEAN_SCALE = lcm(*(a*b for a in range(1, N) for b in range(1, N) if a+b <= N))
LEAVES = tuple(1 << i for i in range(N))
PATTERNS = tuple(tuple(map(int, column)) for column in COLUMNS)
SEPARATIONS = tuple(
    tuple(int(col[i] != col[j]) for col in PATTERNS)
    for i in range(N) for j in range(N)
)

@cache
def leaves(mask):
    return tuple(i for i in range(N) if mask & (1 << i))

@cache
def bipartitions(mask):
    first_bit = mask & -mask
    remaining = mask ^ first_bit
    return tuple((mask ^ right, right) for right in range(1, mask)
                 if right & remaining == right)

@cache
def trees(mask):
    if mask in LEAVES:
        return ((mask, ()),)
    result = []
    for a, b in bipartitions(mask):
        for _, left in trees(a):
            for _, right in trees(b):
                result.append((mask, left + right + ((a, b),)))
    return tuple(result)

def split(mask):
    other = ALL ^ mask
    return min(mask, other) if min(len(leaves(mask)), len(leaves(other))) >= 2 else 0

def splits(merges):
    return frozenset(code for a, b in merges if (code := split(a | b)))

def fitch(column, merges):
    states = {leaf: 1 << value for leaf, value in zip(LEAVES, column)}
    changes = 0
    for a, b in merges:
        overlap = states[a] & states[b]
        states[a | b] = overlap or (states[a] | states[b])
        changes += not overlap
    return changes

def distances(merges=None):
    if merges is None:
        weights = [WEIGHT_SCALE] * len(PATTERNS)
    else:
        weights = [WEIGHT_SCALE * len(set(col)) // (fitch(col, merges) + 1) for col in PATTERNS]
    return tuple(sum(w * different for w, different in zip(weights, pair))
                 for pair in SEPARATIONS)

def options(d, forest):
    return sorted((sum(d[i*N + j] for i in leaves(a) for j in leaves(b))
                   * (MEAN_SCALE // (len(leaves(a)) * len(leaves(b)))), a, b)
                  for a, b in combinations(forest, 2))

def combine(forest, a, b):
    return tuple(sorted([c for c in forest if c not in (a, b)] + [a | b]))

def strict_guide(previous=None):
    d = distances(previous)
    forest, merges, margins = LEAVES, [], []
    while len(forest) > 1:
        ranked = options(d, forest)
        minimum, a, b = ranked[0]
        if len(ranked) > 1:
            margin = ranked[1][0] - minimum
            assert margin > 0
            margins.append(margin)
        merges.append((a, b))
        forest = combine(forest, a, b)
    return tuple(merges), margins

def longest_compatible_prefix(d, target, forest=LEAVES, used=frozenset()):
    if len(forest) == 1:
        assert used == target
        return 0
    ranked = options(d, forest)
    minimum = ranked[0][0]
    length = 0
    for score, a, b in ranked:
        if score != minimum:
            break
        code = split(a | b)
        if not code or code in target:
            remaining = longest_compatible_prefix(
                d, target, combine(forest, a, b), used | ({code} if code else set())
            )
            length = max(length, 1 + remaining)
    return length

def main():
    first, margins_initial = strict_guide()
    second, margins_first = strict_guide(first)
    returned, margins_second = strict_guide(second)
    assert first == returned
    assert splits(first) != splits(second)
    assert first == ((8, 128), (2, 136), (1, 16), (4, 138), (32, 142), (17, 174), (64, 191))
    assert second == ((8, 128), (2, 136), (1, 16), (4, 138), (17, 142), (32, 159), (64, 191))
    outgroup = LEAVES[-1]
    candidates = [merges + ((ALL ^ outgroup, outgroup),)
                  for _, merges in trees(ALL ^ outgroup)]
    assert len(candidates) == len({splits(t) for t in candidates}) == 10395
    prefixes = [longest_compatible_prefix(distances(tree), splits(tree))
                for tree in candidates]
    survivors = [sum(prefix >= step for prefix in prefixes) for step in range(N)]
    assert survivors[-1] == 0
    print(json.dumps({
        "columns": COLUMNS,
        "first_guide_splits": sorted(splits(first)),
        "second_guide_splits": sorted(splits(second)),
        "strict_margin_denominator": WEIGHT_SCALE * MEAN_SCALE,
        "initial_margin_numerators": margins_initial,
        "first_update_margin_numerators": margins_first,
        "second_update_margin_numerators": margins_second,
        "unrooted_topologies": len(candidates),
        "surviving_topologies_after_each_merge": survivors,
    }, indent=2))

if __name__ == "__main__":
    main()
