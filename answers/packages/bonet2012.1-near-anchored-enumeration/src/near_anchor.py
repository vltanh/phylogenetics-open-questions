"""Exact near-anchored quartet compatibility and duplicate-free enumeration.

The BUILD subroutine is classical (Aho et al., 1981). The parameter used here is the
number of input quartets omitting one chosen anchor. Exact rational weights are
NOT supported: this module solves compatibility, not maximum quartet score.
"""
from __future__ import annotations
import argparse
import itertools
import json
from dataclasses import dataclass
from typing import Iterator

Tree = int | tuple['Tree', 'Tree']
Triple = tuple[int, int, int]
Quartet = tuple[int, int, int, int]


def leaves(t: Tree) -> frozenset[int]:
    return frozenset((t,)) if isinstance(t, int) else leaves(t[0]) | leaves(t[1])


def join(a: Tree, b: Tree) -> Tree:
    return (a, b) if min(leaves(a)) < min(leaves(b)) else (b, a)


def clusters(t: Tree) -> set[frozenset[int]]:
    return {leaves(t)} if isinstance(t, int) else {leaves(t)} | clusters(t[0]) | clusters(t[1])


def displays(t: Tree, r: Triple) -> bool:
    a, b, c = r
    return any(a in s and b in s and c not in s for s in clusters(t))


def triples(t: Tree) -> frozenset[Triple]:
    out = set()
    cl = clusters(t)
    for a, b, c in itertools.combinations(sorted(leaves(t)), 3):
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            if any(x in s and y in s and z not in s for s in cl):
                out.add((x, y, z))
    return frozenset(out)


def restrict(t: Tree, subset: frozenset[int]) -> Tree | None:
    if isinstance(t, int):
        return t if t in subset else None
    a, b = restrict(t[0], subset), restrict(t[1], subset)
    if a is None:
        return b
    if b is None:
        return a
    return join(a, b)


def insertions(t: Tree, x: int) -> Iterator[Tree]:
    """All 2s-1 insertions at incoming vertex edges, including above the root."""
    if x in leaves(t):
        raise ValueError('inserted taxon is already present')
    yield join(t, x)
    if not isinstance(t, int):
        for u in insertions(t[0], x):
            yield join(u, t[1])
        for u in insertions(t[1], x):
            yield join(t[0], u)


def build(taxa: frozenset[int], constraints: frozenset[Triple]) -> Tree | None:
    """Classical BUILD, with a deterministic binary refinement of every node."""
    if not all(len(set(r)) == 3 and set(r) <= taxa for r in constraints):
        raise ValueError('BUILD requires distinct triple labels within its taxon set')
    if not taxa:
        return None
    if len(taxa) == 1:
        return next(iter(taxa))
    graph = {v: set() for v in taxa}
    active = []
    for a, b, c in constraints:
        if a in taxa and b in taxa and c in taxa:
            active.append((a, b, c))
            graph[a].add(b)
            graph[b].add(a)
    comps = []
    unseen = set(taxa)
    while unseen:
        start = min(unseen)
        unseen.remove(start)
        component, stack = {start}, [start]
        while stack:
            v = stack.pop()
            for w in graph[v]:
                if w in unseen:
                    unseen.remove(w)
                    component.add(w)
                    stack.append(w)
        comps.append(component)
    if len(comps) == 1:
        return None
    children = []
    for s in sorted(comps, key=min):
        child = build(frozenset(s), frozenset(r for r in active if set(r) <= s))
        if child is None:
            return None
        children.append(child)
    t = children[0]
    for child in children[1:]:
        t = join(t, child)
    return t


def normal_triple(a: int, b: int, c: int) -> Triple:
    return (min(a, b), max(a, b), c)


def normal_quartet(q) -> Quartet:
    if len(q) != 4 or len(set(q)) != 4:
        raise ValueError('every quartet must have four distinct taxa')
    a, b = sorted(q[:2])
    c, d = sorted(q[2:])
    return (a, b, c, d) if a < c else (c, d, a, b)


@dataclass
class Counters:
    oracle_calls: int = 0
    build_calls: int = 0
    prefixes: int = 0
    yielded: int = 0


class Solver:
    def __init__(self, n: int, quartets, anchor: int | None = None):
        if n < 2:
            raise ValueError('at least two taxa required')
        self.n = n
        self.quartets = frozenset(normal_quartet(q) for q in quartets)
        if any(min(q) < 0 or max(q) >= n for q in self.quartets):
            raise ValueError('taxon labels must lie in range(n)')
        if anchor is None:
            anchor = min(range(n), key=lambda r: (sum(r not in q for q in self.quartets), r))
        if anchor not in range(n):
            raise ValueError('anchor outside range(n)')
        self.anchor = anchor
        self.order = tuple(x for x in range(n) if x != anchor)
        self.taxa = frozenset(self.order)
        self.anchored = set()
        self.exceptions = []
        for a, b, c, d in sorted(self.quartets):
            if anchor in (a, b):
                self.anchored.add(normal_triple(c, d, b if a == anchor else a))
            elif anchor in (c, d):
                self.anchored.add(normal_triple(a, b, d if c == anchor else c))
            else:
                self.exceptions.append((a, b, c, d))
        self.anchored = frozenset(self.anchored)
        self.k = len(self.exceptions)
        self.counters = Counters()

    def feasible(self, extra: frozenset[Triple] = frozenset()) -> Tree | None:
        """At most 2^k BUILD calls; only one branch is stored at a time."""
        self.counters.oracle_calls += 1
        for bits in itertools.product((False, True), repeat=self.k):
            roots = set(self.anchored | extra)
            for take_second, (a, b, c, d) in zip(bits, self.exceptions):
                if take_second:
                    roots.update((normal_triple(c, d, a), normal_triple(c, d, b)))
                else:
                    roots.update((normal_triple(a, b, c), normal_triple(a, b, d)))
            self.counters.build_calls += 1
            witness = build(self.taxa, frozenset(roots))
            if witness is not None:
                return witness
        return None

    def enumerate(self, limit: int | None = None) -> Iterator[Tree]:
        """Yield rooted-at-anchor representations once each, in insertion order.

        ``limit`` may stop after two results for a uniqueness test. Output trees
        have leaves X minus anchor; reattach anchor above the root to obtain the
        requested unrooted tree. Empty compatibility sets produce no output.
        """
        if limit is not None and limit < 0:
            raise ValueError('limit must be nonnegative')
        count = 0
        def visit(t: Tree, size: int):
            nonlocal count
            if limit is not None and count >= limit:
                return
            self.counters.prefixes += 1
            if self.feasible(triples(t)) is None:
                return
            if size == len(self.order):
                count += 1
                self.counters.yielded += 1
                yield t
                return
            for u in insertions(t, self.order[size]):
                yield from visit(u, size + 1)
                if limit is not None and count >= limit:
                    return
        if limit != 0:
            yield from visit(self.order[0], 1)

    def uniqueness(self) -> tuple[str, list[Tree]]:
        witnesses = list(self.enumerate(limit=2))
        return ('incompatible' if not witnesses else 'unique' if len(witnesses) == 1 else 'multiple'), witnesses


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', help='JSON with n, quartets; optional anchor')
    p.add_argument('--limit', type=int, default=None)
    p.add_argument('--uniqueness', action='store_true')
    args = p.parse_args()
    with open(args.input) as f:
        data = json.load(f)
    solver = Solver(data['n'], data['quartets'], data.get('anchor'))
    print(json.dumps({'n': solver.n, 'anchor': solver.anchor, 'exceptions': solver.k}))
    if args.uniqueness:
        status, trees = solver.uniqueness()
        print(json.dumps({'status': status, 'witnesses': trees}))
    else:
        for t in solver.enumerate(args.limit):
            print(json.dumps({'tree': t}))
    print(json.dumps({'counters': solver.counters.__dict__}))

if __name__ == '__main__':
    main()
