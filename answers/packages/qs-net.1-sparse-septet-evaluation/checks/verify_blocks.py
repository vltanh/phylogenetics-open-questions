"""Independent checks of dyadic restriction coverage and positive outputs."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
import random

from verify import all_keys
from verify_full import all_septets, every_full_split, normalized, oracle
from reconstruct_full import balanced_splits, block_children, positive_full_splits, window
from sparse_septets import alignment_sextets, sparse_septets


def schedule(n):
    taxa = tuple(range(n))
    stack = [(1 << (n - 1).bit_length(), (0,))]
    seen = set()
    while stack:
        w, cells = stack.pop()
        if (w, cells) in seen:
            assert len(cells) < 8
            continue
        seen.add((w, cells))
        u = window(taxa, w, cells)
        if len(u) <= 8:
            continue
        kids = tuple(block_children(n, w, cells))
        assert len(set(kids)) == len(kids)
        masks = set()
        for v, js in kids:
            assert 1 <= len(js) <= 8
            assert (v, len(js)) < (w, len(cells))
            assert set(window(taxa, v, js)) <= set(u)
            masks.add(sum(1 << x for x in window(taxa, v, js)))
        for r in combinations(u, 8):
            witness = sum(1 << x for x in r)
            assert any(mask & witness == witness for mask in masks)
        stack.extend(kids)


def replay(taxa, table):
    visits = set()

    def audit(state, u):
        assert state not in visits
        visits.add(state)
        assert len(u) <= 8 * state[0]

    balanced = balanced_splits(taxa, table, audit)
    assert len(balanced) <= 10 * comb(len(taxa) - 3, 4)
    expected = {}
    for a, b in every_full_split(taxa):
        value = oracle(table, a, b)
        if min(len(a), len(b)) >= 4:
            assert balanced.get(a, 0) == value, (a, b, value)
        if value:
            expected[normalized(a, b)] = value
    for u in (taxa, tuple(reversed(taxa))):
        rows = list(positive_full_splits(u, table))
        assert len(rows) == len(expected)
        assert {normalized(a, b): v for (a, b), v in rows} == expected


def planted(taxa, group):
    return {(t, d): F(17, 9) for t, d in all_septets(taxa)
            if (set(t) <= group and not (set(d) & group))
            or (set(d) <= group and not (set(t) & group))}


def main():
    for n in range(7, 14):
        schedule(n)
    rng = random.Random(972004)
    for n in (6, 7, 10, 12):
        taxa = tuple(range(n))
        data = {i: ''.join(rng.choice("ACGT") for _ in range(16)) for i in reversed(taxa)}
        direct = {}
        for a, b in all_keys(taxa):
            count = sum(len({data[i][j] for i in a}) == 1
                        and len({data[i][j] for i in b}) == 1
                        and data[a[0]][j] != data[b[0]][j] for j in range(16))
            if count:
                direct[a, b] = count
        assert direct == alignment_sextets(data)
    for n in (8, 9, 10, 11):
        taxa = tuple(11 * i - 13 for i in range(n))
        left = set(taxa[::2])
        good = planted(taxa, left)
        replay(taxa, good)
        damaged = dict(good)
        damaged.pop(next(iter(damaged)))
        replay(taxa, damaged)
        mixed = {k: good.get(k, 0) + F(rng.randrange(9), 19)
                 for k in all_septets(taxa)}
        replay(taxa, mixed)
    # The first five taxa are mostly opposite the anchor.
    taxa = tuple(range(10))
    replay(taxa, planted(taxa, {0, 5, 6, 7}))
    for n in (7, 8):
        columns = list(combinations(range(n), 3))
        seq = {i: ''.join('A' if i in c else 'C' for c in columns) for i in range(n)}
        w = alignment_sextets(seq)
        assert len(w) == 10 * comb(n, 6) and set(w.values()) == {2}
        f = dict(sparse_septets(range(n), w))
        assert len(f) == 35 * comb(n, 7) and set(f.values()) == {2}
    print("Restriction coverage, cache ownership, dense alignments and exact splits passed")


if __name__ == "__main__":
    main()
