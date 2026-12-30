"""Exact PL and exclusion counts from full tagged gene genealogies.

Run with --native to test the same trees against ASTER's objective and
local-support routines. Only the Python standard library is required.
"""

import argparse
import subprocess
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, prod
from pathlib import Path
from typing import NamedTuple


class Node(NamedTuple):
    copies: int
    mother: int
    daughter: int
    token: int
    children: tuple


def join(a, b):
    # A bit names a duplication of the true locus tree. It witnesses a
    # paralog pair iff its two sides appear across the gene fork.
    conflict = a.mother & b.daughter or a.daughter & b.mother
    return Node(a.copies | b.copies, a.mother | b.mother, a.daughter | b.daughter,
                -2 if conflict else -1, (a, b))


class Loci:
    def __init__(self):
        self.leaves = [[] for _ in range(6)]

    def tip(self, species, mother=0, daughter=0):
        copy = 1 << sum(map(len, self.leaves))
        self.leaves[species].append(copy)
        return Node(copy, mother, daughter, species, ())

    def cells(self):
        return tuple(map(sum, self.leaves[:4]))


def distinct(i, j):
    """Different duplications above the x and y species blocks."""
    loci = Loci()
    roots = []
    for x, paired in enumerate((i, j)):
        bit = 1 << x
        roots.append(loci.tip(x, mother=bit))
        d = loci.tip(x, daughter=bit)
        if paired:
            roots.append(loci.tip(4+x, mother=bit))
            d = join(d, loci.tip(4+x, daughter=bit))
        roots.append(d)
    return loci, roots + [loci.tip(2), loci.tip(3)]


def shared(affected, extra=0, order=0):
    """One birth with the indicated focal and nonfocal descendants."""
    loci = Loci()
    species = list(range(affected)) + list(range(4, 4+extra))
    roots = [loci.tip(s, mother=1) for s in species]
    roots.extend(loci.tip(s) for s in range(affected, 4))
    daughters = [loci.tip(s, daughter=1) for s in species]
    if order:
        i = 2 - order
        daughters[i], daughters[2] = daughters[2], daughters[i]
    d = daughters[0]
    for child in daughters[1:]:
        d = join(d, child)
    return loci, roots + [d]


def rankings(roots):
    """Enumerate rooted trees once and count compatible histories."""
    def split(mask):
        k = mask.bit_count()
        if k == 1:
            yield 1, roots[mask.bit_length()-1]
            return
        a = (mask-1) & mask
        while a:
            b = mask ^ a
            if a < b:
                shuffles = comb(k-2, a.bit_count()-1)
                for u, left in parts(a):
                    for v, right in parts(b):
                        yield shuffles*u*v, join(left, right)
            a = (a-1) & mask

    @cache
    def parts(mask):
        return tuple(split(mask))

    yield from split((1 << len(roots))-1)
    parts.cache_clear()


def mrca(tree, marks):
    while True:
        a, b = tree.children
        if a.copies & marks and b.copies & marks:
            return tree
        tree = a if a.copies & marks else b


def pairing(row, side):
    assert sum(bool(x & side) for x in row) == 2
    return next(i-1 for i in (1, 2, 3) if bool(row[i] & side) == bool(row[0] & side))


def by_marks(tree, choices):
    """Direct triple tests. Classes use the physical anchor vertex."""
    anchors = {}
    raw = [0]*3
    for row, triples in choices:
        forks = [mrca(tree, triple) for triple in triples]
        if any(v.token == -2 for v in forks):
            continue
        u = min(forks, key=lambda v: v.copies.bit_count())
        a, b = u.children
        side = a if sum(bool(x & a.copies) for x in row) == 2 else b
        s = pairing(row, side.copies)
        assert anchors.setdefault(u.copies, s) == s
        raw[s] += 1
    return anchors, raw


def by_species_sets(tree, cells):
    """Count eligible side patterns, with and without multiplicities."""
    anchors = {}
    raw = [0]*3

    def visit(v, exterior):
        if not v.children:
            return
        a, b = v.children
        if v.token == -2:
            visit(a, exterior)
            visit(b, exterior)
            return
        slots = (a.copies, b.copies, exterior)
        sizes = tuple(sum(bool(x & block) for x in cells) for block in slots)
        if sizes in ((2, 2, 0), (2, 1, 1), (1, 2, 1)):
            s = pairing(cells, slots[sizes.index(2)])
            anchors[v.copies] = s
            raw[s] += prod((x & (v.copies | exterior)).bit_count() for x in cells)
        visit(a, exterior | b.copies)
        visit(b, exterior | a.copies)

    visit(tree, 0)
    return anchors, raw


def serialize(v):
    yield str(v.token)
    for w in v.children:
        yield from serialize(w)


class Native:
    def __init__(self, binary):
        self.binary = binary.resolve() if binary else None
        self.trees = []
        self.expected = []

    def check(self, tree, expected):
        if self.binary:
            self.trees.append(" ".join(serialize(tree)))
            self.expected.append(expected)
            if len(self.trees) >= 4096:
                self.flush()

    def flush(self):
        if not self.trees:
            return
        data = str(len(self.trees)) + "\n" + "\n".join(self.trees) + "\n"
        out = subprocess.run([str(self.binary)], input=data, stdout=subprocess.PIPE,
                             check=True, text=True)
        actual = [tuple(map(int, line.split())) for line in out.stdout.splitlines()]
        assert len(actual) == len(self.expected)
        for tokens, a, b in zip(self.trees, actual, self.expected):
            assert a == b, (tokens, a, b)
        self.trees.clear()
        self.expected.clear()


def evaluate(name, case, native, expected=None):
    loci, roots = case
    cells = loci.cells()
    choices = [(row, [sum(s) for s in combinations(row, 3)])
               for row in product(*loci.leaves[:4])]
    hist = Counter()
    for weight, tree in rankings(roots):
        anchors, raw = by_marks(tree, choices)
        assert (anchors, raw) == by_species_sets(tree, cells)
        pl = tuple(list(anchors.values()).count(s) for s in range(3))
        native.check(tree, pl)
        hist[pl, tuple(raw)] += weight
    native.flush()
    n = len(roots)
    count = factorial(n)*factorial(n-1) // 2**(n-1)
    assert sum(hist.values()) == count
    totals = tuple(tuple(sum(w * key[rule][s] for key, w in hist.items())
                         for s in range(3)) for rule in range(2))
    if expected:
        assert totals == expected, (name, totals)
    print(name, count, totals, flush=True)
    return tuple(Fraction(x-y, count) for x, y, _ in totals), hist

def verify(native):
    a, _ = evaluate("00", distinct(0, 0), native,
                    ((452, 420, 420), (944, 824, 824)))
    b, h = evaluate("10", distinct(1, 0), native,
                    ((6866, 6195, 6195), (13222, 10774, 10774)))
    assert (b, h) == evaluate("01", distinct(0, 1), native)
    c, _ = evaluate("11", distinct(1, 1), native,
                    ((145794, 126662, 126662), (262848, 195420, 195420)))
    bias = tuple(x-2*y+z for x, y, z in zip(a, b, c))
    assert bias == (Fraction(31, 132300), Fraction(1, 1764))
    arm, _ = evaluate("pair", shared(2), native, ((62, 8, 8), (119, 8, 8)))
    assert arm == (Fraction(3, 10), Fraction(37, 60))
    top, law = evaluate("central", shared(2, 1), native,
                        ((652, 112, 112), (1157, 112, 112)))
    assert top == (Fraction(1, 5), Fraction(209, 540))
    for i in (1, 2):
        assert (top, law) == evaluate(f"central.{i}", shared(2, 1, i), native)
    # Verify the strict threshold ordering by both coefficients of the
    # cross-multiplied expression in the two positive rates.
    assert 0 < bias[0] < bias[1] and bias[0]*top[1] < bias[1]*top[0]
    # For a fixed daughter genealogy the internal contribution can have
    # either sign. Three affected marks need the outside attachment.
    for affected in (3, 4):
        for extra in (0, 1):
            for i, sign in ((0, 1), (1, -1)):
                gap, _ = evaluate(f"daughter.{affected}.{extra}.{i}",
                                  shared(affected, extra, i), native)
                q = Fraction(2, 5+extra) if affected == 3 else Fraction(1)
                assert gap == (sign*q, sign*q)
    print("Mixed differences", *bias)
    if native.binary:
        print("Native objective and local support match every rooted input.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("The exact checks use assertions. Disable Python optimization.")
    parser = argparse.ArgumentParser()
    parser.add_argument("--native", type=Path, help="compiled ASTER scoring harness")
    verify(Native(parser.parse_args().native))
