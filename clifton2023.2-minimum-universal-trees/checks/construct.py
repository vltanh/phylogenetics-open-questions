#!/usr/bin/env python3
"""Build a universal rooted shape, or exhaust profiles to certify an exact minimum."""
from __future__ import annotations

import argparse
from functools import cache
from pathlib import Path

# An empty tuple is a leaf. Every nonempty tuple has two daughters.
LEAF = ()


def node(a, b):
    return (a, b) if a <= b else (b, a)


@cache
def shapes(n):
    if n <= 1:
        return (LEAF,) if n == 1 else ()
    return tuple({node(a, b)
                  for k in range(1, n // 2 + 1)
                  for a in shapes(k) for b in shapes(n-k)})


@cache
def leaves(tree):
    return 1 if tree == LEAF else leaves(tree[0]) + leaves(tree[1])


def newick(tree):
    return "x" if tree == LEAF else "(" + ",".join(map(newick, tree)) + ")"


def parse_newick(s):
    """Read the binary shape Newick format printed by this program."""
    tokens = iter(s.strip())
    def parse(first):
        if first == "x":
            return LEAF
        if first != "(":
            raise ValueError("expected a leaf or open parenthesis")
        a = parse(next(tokens))
        if next(tokens) != ",":
            raise ValueError("expected a comma")
        b = parse(next(tokens))
        if next(tokens) != ")":
            raise ValueError("expected a close parenthesis")
        return node(a, b)
    tree = parse(next(tokens))
    if "".join(tokens) not in ("", ";"):
        raise ValueError("unexpected characters after the tree")
    return tree


@cache
def display(s, h):
    """Literal root-case display check for unlabelled nonplane trees."""
    if s == LEAF:
        return True
    if h == LEAF:
        return False
    a, b = s
    x, y = h
    return (display(s, x) or display(s, y)
            or (display(a, x) and display(b, y))
            or (display(a, y) and display(b, x)))


@cache
def slots(budget):
    if budget == 0:
        return ()
    band = slots(budget // 2)
    return (*band, budget, *band)


@cache
def direct_cost(n, optimize=False):
    if n <= 1:
        return 1, 2
    ranges = range(2, n+1) if optimize else ((704*n + 999) // 1000,)
    def cost(r):
        return (sum(direct_cost(j, optimize)[0] for j in slots(n-r))
                + direct_cost(r-1, optimize)[0] + direct_cost(n//2, optimize)[0])
    return min((cost(r), r) for r in ranges)


@cache
def direct(n, optimize=False):
    if n <= 1:
        return LEAF
    _, r = direct_cost(n, optimize)
    tree = node(direct(r-1, optimize), direct(n//2, optimize))
    for k in reversed(slots(n-r)):
        tree = node(direct(k, optimize), tree)
    return tree


class Profiles:
    """Track only the daughter closure of the current demands."""
    def __init__(self, demands):
        closure = set()
        work = list(demands)
        while work:
            s = work.pop()
            if s not in closure:
                closure.add(s)
                work.extend(s)
        self.patterns = sorted(closure | {LEAF}, key=lambda t: (leaves(t), t))
        self.bits = {s: 1 << j for j, s in enumerate(self.patterns)}
        self.full = sum(self.bits[s] for s in set(demands))
        self.fields = [{}, {}]
        for s in self.patterns[1:]:
            for side, child in enumerate(s):
                bit = self.bits[child]
                dest = self.fields[side]
                dest[bit] = dest.get(bit, 0) | self.bits[s]

    def project(self, mask):
        l = r = 0
        first, second = self.fields
        while mask:
            bit = mask & -mask
            l |= first.get(bit, 0)
            r |= second.get(bit, 0)
            mask ^= bit
        return l, r

    def solve(self, cap):
        """Return a least-size witness for these demands, if size is at most cap."""
        if cap < 1:
            return None
        profile = self.bits[LEAF]
        if self.full & profile == self.full:
            return LEAF
        rows = [[], [(profile, *self.project(profile), LEAF)]]
        for size in range(2, cap + 1):
            gained = {}
            for a in range(1, size // 2 + 1):
                for u, al, ar, left in rows[a]:
                    for v, bl, br, right in rows[size-a]:
                        p = u | v | (al & br) | (ar & bl)
                        if p & self.full == self.full:
                            return node(left, right)
                        if size < cap and p not in gained:
                            gained[p] = (left, right)
            if size < cap:
                maximal = []
                for p in sorted(gained, key=int.bit_count, reverse=True):
                    if not any(p & q == p for q, *_ in maximal):
                        maximal.append((p, *self.project(p), node(*gained[p])))
                rows.append(maximal)
        return None


def relevant(n, cap):
    """Build a minimum by learning only demands missing from current candidates."""
    targets = set(shapes(n))
    required = set()
    while True:
        candidate = Profiles(required).solve(cap)
        if candidate is None:
            return None
        missing = [p for p in targets if not display(p, candidate)]
        if not missing:
            return candidate
        # The first key favors a larger smaller daughter, followed by a
        # deterministic tree ordering for reproducible ties.
        required.add(max(missing, key=lambda x: (leaves(x[0]) if x else 0, x)))


def check():
    expected = (1, 2, 3, 5, 6, 9, 10, 14)
    for n, want in enumerate(expected[:8], 1):
        target_list = shapes(n)
        direct_tree = direct(n, True)
        assert all(display(p, direct_tree) for p in target_list)
        result = Profiles(target_list).solve(leaves(direct_tree))
        assert leaves(result) == want and all(display(p, result) for p in target_list)
        assert relevant(n, want) is not None and relevant(n, want - 1) is None
    for n, budget, count in ((14, 34, 2179), (15, 36, 4850)):
        witness = parse_newick(Path(__file__).with_name(f"order{n}.nwk").read_text())
        assert leaves(witness) == budget
        assert len(shapes(n)) == count
        assert all(display(p, witness) for p in shapes(n))
    print("Verified optima through eight targets and every shape at orders fourteen and fifteen.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int)
    parser.add_argument("--exact", action="store_true")
    parser.add_argument("--cap", type=int)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
        return
    if args.n is None or args.n <= 0:
        parser.error("provide a positive order n, or --check")
    tree = direct(args.n, True)
    if args.exact:
        tree = relevant(args.n, args.cap if args.cap is not None else leaves(tree))
        if tree is None:
            print("No universal host lies within the budget.")
            return
    print(f"{leaves(tree)} leaves")
    print(newick(tree) + ";")


if __name__ == "__main__":
    main()
