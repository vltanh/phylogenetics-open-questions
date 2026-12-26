"""Exact placement counts, tree scores, split bounds and likelihood envelopes."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial
from random import Random

GAP = "-"
STATES = "0123"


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


@cache
def rooted(n, edges):
    adjacent = {v: [] for v in range(2 * n - 2)}
    for u, v in edges:
        adjacent[u].append(v)
        adjacent[v].append(u)
    # Place a binary root on the edge incident to leaf zero.
    def recurse(v, parent):
        return (v, tuple(recurse(w, v) for w in adjacent[v] if w != parent))
    return 2*n-2, ((0, ()), recurse(adjacent[0][0], 0))


def canonical_split(clade, n):
    return clade if 0 in clade else frozenset(range(n)) - clade


@cache
def clades(n, edges):
    result = []
    def descend(node):
        v, children = node
        if not children:
            return frozenset({v})
        parts = tuple(map(descend, children))
        result.extend(parts)
        return frozenset.union(*parts)
    assert descend(rooted(n, edges)) == frozenset(range(n))
    assert len(set(result)) == len(result) == 2*n-2
    return tuple(result)


@cache
def splits(n, edges):
    result = frozenset(canonical_split(s, n) for s in clades(n, edges)
                       if 2 <= len(s) <= n-2)
    assert len(result) == n-3
    return result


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
    u, v, w = pad_lengths
    for pad, offsets in ((u, [0]*n), (v+1, [1]+[0]*(n-1)), (w+n-1, range(n))):
        rows = ("2"*pad,)*n
        true_blocks.append(rows)
        candidate_blocks.append(shifted_block(rows, offsets))
    for side in clades(n, reference):
        rows = tuple("1" if i in side else "0" for i in range(n))
        offsets = [int(i in side) for i in range(n)]
        true_blocks.append(rows)
        candidate_blocks.append(shifted_block(rows, offsets))
    for side in clades(n, target):
        rows = ("10",)*n
        offsets = [int(i in side) for i in range(n)]
        true_blocks.append(rows)
        candidate_blocks.append(shifted_block(rows, offsets))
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
            Fraction(common, len(target_pairs)) if target_pairs else Fraction(0),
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
        lower += count * max(0, len(states) - 1)
        if len(states) == 2 and GAP not in column:
            group = frozenset(i for i, c in enumerate(column) if c == column[0])
            split = canonical_split(group, n)
            if split in splits0:
                weights[split] += count
    for tree in trees(n):
        missed = splits0 - set(splits(n, tree))
        assert parsimony(n, tree, patterns) >= lower + sum(weights[s] for s in missed)


def check_pattern_constructions():
    rng = Random(20261203)
    for n in (4, 5, 6):
        topologies = trees(n)
        assert len(topologies) == {4: 3, 5: 15, 6: 105}[n]
        pairs = list(product(topologies, repeat=2)) if n < 6 else [
            (rng.choice(topologies), rng.choice(topologies)) for _ in range(90)
        ]
        references = {}
        for t, u in pairs:
            for lengths in ((0, 0, 0), (77, 0, 0), (0, 77, 0), (0, 0, 77), (25, 17, 35)):
                ref, est = align(n, t, u, lengths)
                assert all(a.replace(GAP, "") == b.replace(GAP, "")
                           for a, b in zip(ref, est, strict=True))
                assert len(set(ref)) == n
                assert references.setdefault((t, sum(lengths)), ref) == ref
                assert_winner(n, ref, t)
                patterns = assert_winner(n, est, u)
                check_split_budget(n, t, patterns)
                sp, precision, tc = scores(ref, est)
                assert 0 <= tc <= sp <= tc + (1 - tc) * Fraction(n - 2, n)
                d, width = len(ref[0]), len(est[0])
                assert 0 <= precision-sp <= Fraction(width-d, d)
                assert (sp, precision, tc) == expected_scores(n, t, u, lengths)
                assert d == sum(lengths)+n+3*(2*n-2)
                assert width == sum(lengths)+2*n+5*(2*n-2)


def expected_scores(n, t, u, lengths):
    """Count agreements and row overlap losses from split sizes and offsets."""
    a, b, c = lengths
    count = comb(n, 2)
    d = a+b+c+n+3*(2*n-2)
    hit = a*count + (b+1)*comb(n-1, 2)
    loss = n-1 + (n**3-n)//6
    for tree, multiplicity in ((t, 1), (u, 2)):
        for side in clades(n, tree):
            separated = len(side)*(n-len(side))
            hit += multiplicity*(count-separated)
            loss += separated
    return Fraction(hit, d*count), Fraction(hit, d*count-loss), Fraction(a, d)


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
        if good_mix == (0, 800, 0):
            assert (sg, pg, tg) == (Fraction(409, 822), Fraction(818, 1627), 0)
            assert (sb, pb, tb) == (Fraction(63, 274), Fraction(378, 1627), Fraction(30, 137))


def check_certificate():
    n = 4
    t, u, _ = trees(n)
    x, y = (next(iter(splits(n, tree))) for tree in (t, u))
    encode = lambda side: tuple("1" if i in side else "0" for i in range(n))
    patterns = Counter([encode(x), encode(y)])
    assert parsimony(n, t, patterns) == parsimony(n, u, patterns) == 3
    assert parsimony(n, t, patterns) - 2 == 1
    for col in product(STATES+GAP, repeat=n):
        for base in trees(n):
            check_split_budget(n, base, Counter([col]))


@cache
def jc(n, tree, ps, col):
    """Exact likelihood by pruning with one transition parameter per edge."""
    def visit(node):
        v, children = node
        if not children:
            return [Fraction(col[v] in (s, GAP)) for s in STATES]
        result = [Fraction(1)]*4
        for child in children:
            p = ps[child[0]]
            mass = visit(child)
            result = [a*((1-4*p)*b+p*sum(mass)) for a, b in zip(result, mass)]
        return result
    return sum(visit(rooted(n, tree))) / 4


def check_likelihood():
    n = 4
    e = 2*n-2
    ref, est = align(n, *trees(n)[:2], (0, 0, 0))
    opaque = ("2",)*n
    for rows in (ref, est):
        core = tuple(zip(*rows, strict=True))
        k = len(core)
        for tree in trees(n):
            score = parsimony(n, tree, Counter(core))
            for m in (1, 4, 27, 128):
                small = (Fraction(1, 4*m),)*e
                scale = Fraction(1, 4**m * m**score)
                lo = scale / 4**(k+(k+1)*e+score)
                hi = scale * factorial(score) * 4**(e*k)
                for ps in (small, (Fraction(0),)*e, (Fraction(1, 4),)*e,
                           tuple(Fraction(i, 4*e) for i in range(e))):
                    const = jc(n, tree, ps, opaque)
                    assert 0 <= 4*const <= 1-3*max(ps)
                    likelihood = const**m
                    for col in core:
                        likelihood *= jc(n, tree, ps, col)
                    assert 0 <= likelihood <= hi
                    if ps == small:
                        assert lo <= likelihood


if __name__ == "__main__":
    check_pattern_constructions()
    check_rank_reversals()
    check_certificate()
    check_likelihood()
    print("Placements, score reversals, parsimony, split bounds and likelihood envelopes passed")
