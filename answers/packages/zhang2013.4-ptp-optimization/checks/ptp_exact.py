#!/usr/bin/env python3
"""Exact original two-rate PTP optimization on rooted, binary, positive-length trees.

The public functions use Fraction throughout. The CLI accepts a rooted binary Newick
with optional internal labels, quoted labels, and bracket comments. Root stem length
(if present) is ignored: it is not an edge of the input rooted tree.
"""
from __future__ import annotations
import argparse
from dataclasses import dataclass
from fractions import Fraction
from functools import cached_property
import json
from pathlib import Path


@dataclass(eq=False)
class Tree:
    label: str = ""
    left: Tree | None = None
    right: Tree | None = None
    a: Fraction = Fraction(0)
    b: Fraction = Fraction(0)

    @cached_property
    def internal(self):
        return 0 if self.left is None else 1 + self.left.internal + self.right.internal

    @cached_property
    def total(self):
        return Fraction(0) if self.left is None else self.a + self.b + self.left.total + self.right.total

    def labels(self):
        return [self.label] if self.left is None else self.left.labels() + self.right.labels()


@dataclass(eq=False, frozen=True)
class State:
    count: int                     # number of expanded internal vertices
    length: Fraction
    node: Tree
    left: State | None = None
    right: State | None = None

    def species(self):
        if self.left is None:
            return [self.node.labels()]
        return self.left.species() + self.right.species()


def extrema(t: Tree):
    """Map expanded-node count to (minimum-length state, maximum-length state).

    At most four endpoint combinations are visited per child count pair. Updating a
    fiber's two extrema is constant arithmetic work, and does not scan old states.
    """
    stop = State(0, Fraction(0), t)
    out = {0: (stop, stop)}
    if t.left is None:
        return out
    left, right = extrema(t.left), extrema(t.right)
    for le in left.values():
        for re in right.values():
            for x in le:
                for y in re:
                    k, length = 1 + x.count + y.count, t.a + t.b + x.length + y.length
                    z = State(k, length, t, x, y)
                    if k not in out:
                        out[k] = (z, z)
                    else:
                        lo, hi = out[k]
                        out[k] = (z if length < lo.length else lo,
                                  z if length > hi.length else hi)
    return out


def process_profile(count: int, length: Fraction):
    """Profile likelihood with common factor exp(-count) omitted."""
    if count == 0:
        if length != 0:
            raise ValueError("Empty processes must have zero total length")
        return Fraction(1)
    if length <= 0:
        raise ValueError("Nonempty processes must have strictly positive total length")
    return (Fraction(count) / length) ** count


def profile(t: Tree, state: State, ordered=False):
    n, k, total, length = 2 * t.internal, 2 * state.count, t.total, state.length
    if ordered and 0 < k < n and length * n < k * total:
        # Constrained optimum occurs at equality of the two rates.
        return process_profile(n, total)
    return process_profile(k, length) * process_profile(n-k, total-length)


def solve(t: Tree, ordered=False, species=None):
    table = extrema(t)
    candidates = [s for pair in table.values() for s in pair]
    if species is not None:
        candidates = [s for s in candidates if s.count + 1 == species]
        if not candidates:
            raise ValueError("Requested species count is infeasible")
    return max(candidates, key=lambda s: profile(t, s, ordered))


class NewickParser:
    def __init__(self, text):
        self.text, self.i = text, 0

    def skip(self):
        while self.i < len(self.text):
            if self.text[self.i].isspace():
                self.i += 1
            elif self.text[self.i] == '[':
                end = self.text.find(']', self.i + 1)
                if end < 0:
                    raise ValueError("Unterminated Newick comment")
                self.i = end + 1
            else:
                break

    def peek(self):
        self.skip()
        return self.text[self.i:self.i+1]

    def take(self, c):
        if self.peek() != c:
            raise ValueError(f"Expected {c!r} at position {self.i}")
        self.i += 1

    def label(self):
        self.skip()
        if self.peek() == "'":
            self.i += 1
            out = []
            while self.i < len(self.text):
                c = self.text[self.i]
                self.i += 1
                if c == "'":
                    if self.i < len(self.text) and self.text[self.i] == "'":
                        self.i += 1
                    else:
                        return ''.join(out)
                out.append(c)
            raise ValueError("Unterminated quoted label")
        start = self.i
        while self.i < len(self.text) and self.text[self.i] not in ',():;[]' and not self.text[self.i].isspace():
            self.i += 1
        return self.text[start:self.i]

    def subtree(self):
        if self.peek() == '(':
            self.take('(')
            left, a = self.subtree()
            self.take(',')
            right, b = self.subtree()
            self.take(')')
            if a is None or b is None or a <= 0 or b <= 0:
                raise ValueError("Every non-root branch must have a strictly positive length")
            node = Tree(self.label(), left, right, a, b)
        else:
            label = self.label()
            if not label:
                raise ValueError("Leaf label required")
            node = Tree(label)
        length = None
        if self.peek() == ':':
            self.take(':')
            token = self.label()
            length = Fraction(token)
        return node, length

    def parse(self):
        tree, _root_stem = self.subtree()
        self.take(';')
        if self.peek():
            raise ValueError("Extra content after first Newick tree")
        if len(tree.labels()) != len(set(tree.labels())):
            raise ValueError("Leaf labels must be unique")
        return tree


def parse_newick(text):
    return NewickParser(text).parse()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('newick', type=Path)
    ap.add_argument('--ordered', action='store_true', help='Require speciation rate <= coalescent rate')
    ap.add_argument('--species', type=int, help='Restrict to exactly this many species')
    args = ap.parse_args()
    t = parse_newick(args.newick.read_text())
    s = solve(t, args.ordered, args.species)
    n, k = 2*t.internal, 2*s.count
    val = profile(t, s, args.ordered)
    print(json.dumps({'model':'original two-rate PTP', 'ordered_rates':args.ordered,
        'leaves':len(t.labels()), 'edges':n, 'total_length':str(t.total),
        'speciation_edges':k, 'speciation_length':str(s.length),
        'species':s.species(), 'profile_without_common_exp_minus_edges':str(val),
        'count_pair_budget':t.internal*(t.internal+1)//2}, indent=2))


if __name__ == '__main__':
    main()
