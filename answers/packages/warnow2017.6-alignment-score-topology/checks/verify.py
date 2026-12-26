"""Exact checks of residue-level alignment scores and full-tree parsimony."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from random import Random

GAP = "-"
STATES = "ACG"


@cache
def trees(n):
    """Generate all binary unrooted trees by extending the previous taxon set."""
    if n == 3:
        return (((0, n), (1, n), (2, n)),)
    collection = []
    for edges in trees(n - 1):
        # Renumber the internal nodes to leave n-1 available for the new leaf.
        moved = tuple((u + (u >= n - 1), v + (v >= n - 1)) for u, v in edges)
        internal = 2 * n - 3
        for index, (u, v) in enumerate(moved):
            collection.append(moved[:index] + moved[index + 1:]
                              + ((u, internal), (v, internal), (n - 1, internal)))
    return tuple(collection)


def rooted(n, edges):
    adjacent = {v: [] for v in range(2 * n - 2)}
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)
    # Root the unrooted tree next to leaf 0, allowing the root to have degree 3.
    def recurse(v, parent):
        return (v, tuple(recurse(w, v) for w in adjacent[v] if w != parent))
    return recurse(adjacent[0][0], None)


def canonical_split(clade, n):
    return clade if 0 in clade else frozenset(range(n)) - clade


@cache
def splits(n, edges):
    result = set()
    def descend(node):
        v, children = node
        if not children:
            return frozenset({v})
        taxa = frozenset().union(*(descend(child) for child in children))
        if 2 <= len(taxa) <= n - 2:
            result.add(canonical_split(taxa, n))
        return taxa
    descend(rooted(n, edges))
    return tuple(sorted(result, key=lambda r: tuple(sorted(r))))


def shifted_block(rows, offsets):
    assert len(rows) == len(offsets)
    shift = min(offsets)
    offsets = [v - shift for v in offsets]
    end = max(offsets)
    return tuple(GAP * delay + row + GAP * (end - delay)
                 for row, delay in zip(rows, offsets))


def align(n, reference, target, pad_lengths):
    true_blocks = []
    candidate_blocks = []
    for pad, offsets in zip(pad_lengths, ([0] * n, [0] * (n - 1) + [1], range(n)), strict=True):
        if pad > 0:
            rows = ("G" * pad,) * n
            true_blocks.append(rows)
            candidate_blocks.append(shifted_block(rows, offsets))
    s = n - 3
    copies = 2 * s * (n - 1) + 2
    for source, desired in zip(splits(n, reference), splits(n, target), strict=True):
        rows = tuple(("AC" if i in source else "CA") * (copies // 2) for i in range(n))
        offsets = [int((i in source) != (i in desired)) for i in range(n)]
        true_blocks.append(rows)
        candidate_blocks.append(shifted_block(rows, offsets))
    individual_markers = tuple("C" * i + "A" + "C" * (n-i-1) for i in range(n))
    true_blocks.append(individual_markers)
    candidate_blocks.append(individual_markers)
    concatenate = lambda blocks: tuple("".join(parts) for parts in zip(*blocks, strict=True))
    return concatenate(true_blocks), concatenate(candidate_blocks)


def alignment_units(rows):
    indices = [0] * len(rows)
    pairs, columns = set(), set()
    for column in zip(*rows, strict=True):
        column_ids = []
        for leaf, character in enumerate(column):
            if character != GAP:
                column_ids.append((leaf, indices[leaf]))
                indices[leaf] += 1
        assert column_ids
        pairs.update(combinations(column_ids, 2))
        columns.add(tuple(column_ids))
    return pairs, columns


def scores(reference, candidate):
    source_pairs, source_columns = alignment_units(reference)
    target_pairs, target_columns = alignment_units(candidate)
    common = len(source_pairs & target_pairs)
    return (Fraction(common, len(source_pairs)),
            Fraction(common, len(target_pairs)),
            Fraction(len(source_columns & target_columns), len(source_columns)))


@cache
def cost(n, edges, column):
    # Sankoff recurrence with unit changes, evaluated independently of split tests.
    def compute(node):
        v, children = node
        if not children:
            return tuple(0 if column[v] in (a, GAP) else n for a in STATES)
        costs = [compute(child) for child in children]
        return tuple(sum(min(c[j] + (i != j) for j in range(len(c))) for c in costs)
                     for i in range(len(STATES)))
    return min(compute(rooted(n, edges)))


def parsimony(n, edges, patterns):
    return sum(count * cost(n, edges, column) for column, count in patterns.items())


def assert_winner(n, alignment, winner):
    patterns = Counter(zip(*alignment, strict=True))
    length = parsimony(n, winner, patterns)
    assert all(parsimony(n, tree, patterns) > length
               for tree in trees(n) if tree != winner)
    return patterns


def check_split_budget(n, reference, patterns):
    splits0 = set(splits(n, reference))
    weights = Counter()
    lower = 0
    for column, count in patterns.items():
        states = set(column) - {GAP}
        lower += count * (len(states) - 1)
        if len(states) == 2 and GAP not in column:
            group = frozenset(i for i, c in enumerate(column) if c == column[0])
            split = canonical_split(group, n)
            if split in splits0:
                weights[split] += count
    for tree in trees(n):
        missed = splits0 - set(splits(n, tree))
        assert parsimony(n, tree, patterns) >= lower + sum(weights[s] for s in missed)


def check_pattern_constructions():
    tested = 0
    rng = Random(20261203)
    for n in (4, 5, 6):
        topologies = trees(n)
        assert len(topologies) == {4: 3, 5: 15, 6: 105}[n]
        pairs = list(product(topologies, repeat=2)) if n < 6 else [
            (rng.choice(topologies), rng.choice(topologies)) for _ in range(90)
        ]
        for t, u in pairs:
            for lengths in ((45, 0, 0), (0, 45, 0), (0, 0, 45), (25, 17, 35)):
                ref, est = align(n, t, u, lengths)
                assert all(a.replace(GAP, "") == b.replace(GAP, "")
                           for a, b in zip(ref, est, strict=True))
                assert len(set(ref)) == n
                assert_winner(n, ref, t)
                patterns = assert_winner(n, est, u)
                check_split_budget(n, t, patterns)
                sp, precision, tc = scores(ref, est)
                assert 0 <= tc <= sp <= tc + (1 - tc) * Fraction(n - 2, n)
                assert precision >= sp  # reference pairs outnumber or equal predicted pairs
                tested += 1
    return tested


def check_rank_reversals():
    n = 4
    first, second, _ = trees(n)
    for good_mix, wrong_mix, good_sp, good_tc in (
        ((0, 0, 800), (800, 0, 0), False, False),
        ((0, 800, 0), (180, 0, 620), True, False),
        ((180, 0, 620), (0, 800, 0), False, True),
        ((800, 0, 0), (0, 0, 800), True, True),
    ):
        ref_good, good = align(n, first, first, good_mix)
        ref_bad, bad = align(n, first, second, wrong_mix)
        assert ref_good == ref_bad
        sg, pg, tg = scores(ref_good, good)
        sb, pb, tb = scores(ref_bad, bad)
        assert sg != sb and pg != pb and tg != tb
        assert (sg > sb) == (pg > pb) == good_sp
        assert (tg > tb) == good_tc


if __name__ == "__main__":
    print(check_pattern_constructions(), "constructed pairs checked across all candidate trees")
    check_rank_reversals()
    print("All four strict SP/TC ordering combinations verified")
