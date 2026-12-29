#!/usr/bin/env python3
"""Exact hard-polytomy reconciliation profiles, using only the standard library.

Input JSON: {"species": [subtree,...] or "leaf-name", "gene": likewise}.
Species leaves must be distinct; gene leaves are species names (copies may repeat).
Every internal input node has at least two children. A gene node with >2 children
can be a simultaneous speciation, never a multiple duplication. Root placement is
free by default; --pin-root enforces the Doyon LCA-root convention. --stem adds a
single ancestral species edge; it is absent by default.

Outputs distinguish assignments of the input gene vertices to species cells.
Unobserved extinct duplications, continuous event times, binary resolutions of
soft polytomies and different orders of events on one edge are not counted.
"""
from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from itertools import product
import json
from pathlib import Path
import random
from typing import Iterator

Address = tuple[int, ...]
Cell = tuple[Address, bool]  # True: edge ending at address; False: vertex.
Profile = Counter[tuple[int, int]]
ONE = Counter({(0, 0): 1})


def prefix(p: Address, q: Address) -> bool:
    return q[:len(p)] == p


def compatible(c: Cell, d: Cell) -> bool:
    return prefix(c[0], d[0]) and (c[0] != d[0] or c[1])


def rank(c: Cell) -> int:
    return 2 * len(c[0]) + (0 if c[1] else 1)


def add(*ps: Profile) -> Profile:
    out: Profile = Counter()
    for p in ps:
        out.update(p)
    return out


def shift(p: Profile, duplication: int = 0, loss: int = 0) -> Profile:
    return Counter({(d + duplication, l + loss): n for (d, l), n in p.items()})


def multiply(*ps: Profile) -> Profile:
    out = ONE.copy()
    for p in ps:
        out = Counter({}) if not p else convolution(out, p)
    return out


def convolution(p: Profile, q: Profile) -> Profile:
    out: Profile = Counter()
    for (d, l), n in p.items():
        for (e, k), m in q.items():
            out[d + e, l + k] += n * m
    return out


@dataclass(frozen=True)
class Gene:
    children: tuple["Gene", ...] = ()
    label: str | None = None

    @classmethod
    def parse(cls, value: object) -> "Gene":
        if isinstance(value, str):
            return cls(label=value)
        if not isinstance(value, list) or len(value) < 2:
            raise ValueError("every internal gene node must have at least two children")
        return cls(tuple(cls.parse(x) for x in value))


class Instance:
    def __init__(self, species: object, gene: object, *, stem: bool = False,
                 pin_root: bool = False):
        self.children: dict[Address, tuple[Address, ...]] = {}
        self.leaf: dict[str, Address] = {}

        def read(s: object, p: Address) -> None:
            if isinstance(s, str):
                if s in self.leaf:
                    raise ValueError("species leaf names must be distinct")
                self.leaf[s] = p
                self.children[p] = ()
            elif isinstance(s, list) and len(s) >= 2:
                self.children[p] = tuple(p + (i,) for i in range(len(s)))
                for i, x in enumerate(s):
                    read(x, p + (i,))
            else:
                raise ValueError("every internal species node must have at least two children")

        read(species, ())
        self.species = sorted(self.children, key=lambda p: (-len(p), p))
        self.cells = tuple((p, e) for p in self.children for e in (False, True)
                           if not e or p or stem)
        self.stem = stem
        self.pin_root = pin_root
        self.gene = Gene.parse(gene)
        self.nodes: list[Gene] = []
        self.gchildren: dict[int, tuple[int, ...]] = {}
        self.labels: dict[int, tuple[Address, ...]] = {}

        def register(g: Gene) -> int:
            children = tuple(register(h) for h in g.children)
            u = len(self.nodes)
            self.nodes.append(g)
            self.gchildren[u] = children
            if children:
                self.labels[u] = tuple(sorted({p for h in children for p in self.labels[h]}))
            else:
                if g.label not in self.leaf:
                    raise ValueError(f"gene label {g.label!r} absent from species tree")
                self.labels[u] = (self.leaf[g.label],)
            return u

        self.root = register(self.gene)
        self.lca: dict[int, Address] = {}
        self.branches: dict[tuple[int, Address], tuple[Address, ...] | None] = {}
        for u in self.gchildren:
            labels = self.labels[u]
            p = labels[0]
            while not all(prefix(p, q) for q in labels):
                p = p[:-1]
            self.lca[u] = p
            # Distinct daughter cones can only occur at the gene node's LCA.
            # Child LCAs force the cones, with no matching/permutation search.
            bs = []
            for h in self.gchildren[u]:
                q = self.lca[h]
                if len(q) <= len(p):
                    break
                bs.append(p + (q[len(p)],))
            self.branches[u, p] = (tuple(bs) if bs and
                len(bs) == len(self.gchildren[u]) and len(set(bs)) == len(bs) else None)

    def allowed(self, u: int, c: Cell) -> bool:
        p, edge = c
        cs = self.gchildren[u]
        if not cs:
            return c == (self.labels[u][0], False)
        if edge:
            return len(cs) == 2 and all(prefix(p, q) for q in self.labels[u])
        return self.branches.get((u, p)) is not None

    def edge_loss(self, c: Cell, d: Cell) -> int:
        """Lost daughter branches at every strictly intervening species vertex."""
        return sum(len(cs) - 1 for p, cs in self.children.items() if cs and
                   prefix(c[0], p) and (p != c[0] or c[1]) and
                   prefix(p, d[0]) and p != d[0])

    def event_loss(self, u: int, c: Cell) -> int:
        return (len(self.children[c[0]]) - len(self.gchildren[u])
                if self.gchildren[u] and not c[1] else 0)

    def profile(self) -> Profile:
        """O(|G||S|) semiring operations; sparse polynomial costs are additional."""
        self.vertex: dict[tuple[int, Address], Profile] = {}
        self.edge: dict[tuple[int, Address], Profile] = {}
        self.aggregate: dict[tuple[int, Address], Profile] = {}
        for u, g in enumerate(self.nodes):
            for v in self.species:
                cs = self.gchildren[u]
                if not cs:
                    vx = ONE.copy() if v == self.labels[u][0] else Counter()
                else:
                    bs = self.branches.get((u, v))
                    vx = shift(multiply(*(self.aggregate[h, w] for h, w in zip(cs, bs))),
                               loss=len(self.children[v]) - len(cs)) if bs else Counter()
                ed = (shift(multiply(*(self.aggregate[h, v] for h in cs)), duplication=1)
                      if len(cs) == 2 and (v or self.stem) else Counter())
                self.vertex[u, v], self.edge[u, v] = vx, ed
                below = add(*(self.aggregate[u, w] for w in self.children[v]))
                self.aggregate[u, v] = add(vx, ed, shift(below,
                    loss=max(0, len(self.children[v]) - 1)))
        if self.pin_root:
            return self.vertex[self.root, self.lca[self.root]].copy()
        # Root arrival is free: count root cells without charging a path from () to them.
        return add(*(self.vertex[self.root, v] for v in self.children),
                   *(self.edge[self.root, v] for v in self.children))

    def valid_global(self, a: tuple[Cell, ...]) -> bool:
        if any(not self.allowed(u, c) for u, c in enumerate(a)):
            return False
        if self.pin_root and a[self.root] != (self.lca[self.root], False):
            return False
        for u in self.gchildren:
            stack = list(self.gchildren[u])
            while stack:
                h = stack.pop()
                if not compatible(a[u], a[h]):
                    return False
                stack.extend(self.gchildren[h])
        return True

    def cost(self, a: tuple[Cell, ...]) -> tuple[int, int]:
        dup = sum(c[1] for c in a)
        loss = sum(self.event_loss(u, c) for u, c in enumerate(a))
        loss += sum(self.edge_loss(a[u], a[h]) for u, cs in self.gchildren.items() for h in cs)
        return dup, loss

    def brute_force(self) -> tuple[Profile, set[tuple[Cell, ...]]]:
        """Independent whole-mapping specification, not the aggregate recurrence."""
        domains = [[c for c in self.cells if self.allowed(u, c)] for u in self.gchildren]
        solutions = {a for a in product(*domains) if self.valid_global(a)}
        return Counter(self.cost(a) for a in solutions), solutions

    def enumerate(self) -> Iterator[tuple[Cell, ...]]:
        """Productive, duplicate-free explicit-map output. No adjacency promise."""
        if not hasattr(self, "vertex"):
            self.profile()

        def extend(u: int, v: Address) -> Iterator[dict[int, Cell]]:
            if self.edge[u, v]:
                yield from at(u, (v, True))
            if self.vertex[u, v]:
                yield from at(u, (v, False))
            for w in self.children[v]:
                if self.aggregate[u, w]:
                    yield from extend(u, w)

        def at(u: int, c: Cell) -> Iterator[dict[int, Cell]]:
            cs = self.gchildren[u]
            if not cs:
                yield {u: c}
                return
            starts = ((c[0],) * len(cs) if c[1] else self.branches[u, c[0]])
            assert starts is not None
            # Keep output-prefix dictionaries, never an entire output family
            # (itertools.product would materialize its component iterators).
            def combine(i: int, partial: dict[int, Cell]) -> Iterator[dict[int, Cell]]:
                if i == len(cs):
                    yield partial
                    return
                for child in extend(cs[i], starts[i]):
                    yield from combine(i + 1, partial | child)
            yield from combine(0, {u: c})

        roots = ([(self.lca[self.root], False)] if self.pin_root else self.cells)
        for c in roots:
            table = self.edge if c[1] else self.vertex
            if table[self.root, c[0]]:
                for a in at(self.root, c):
                    yield tuple(a[u] for u in self.gchildren)

    def sample(self, rng: random.Random | None = None) -> tuple[Cell, ...]:
        """Exactly uniform over cell maps, using integer weighted choices."""
        rng = rng or random.Random()
        if not hasattr(self, "vertex"):
            self.profile()

        def choose(options):
            options = [(x, n) for x, n in options if n]
            total = sum(n for _, n in options)
            if not total:
                raise ValueError("the reconciliation space is empty")
            k = rng.randrange(total)
            for x, n in options:
                if k < n:
                    return x
                k -= n
            raise AssertionError("unreachable weighted-choice fallthrough")

        def extend(u, v):
            choice = choose([(("edge", v), sum(self.edge[u, v].values())),
                             (("vertex", v), sum(self.vertex[u, v].values()))] +
                            [(("descend", w), sum(self.aggregate[u, w].values()))
                             for w in self.children[v]])
            kind, w = choice
            return extend(u, w) if kind == "descend" else at(u, (w, kind == "edge"))

        def at(u, c):
            cs = self.gchildren[u]
            out = {u: c}
            if cs:
                starts = (c[0],) * len(cs) if c[1] else self.branches[u, c[0]]
                for h, w in zip(cs, starts):
                    out.update(extend(h, w))
            return out

        roots = ([(self.lca[self.root], False)] if self.pin_root else self.cells)
        c = choose([(c, sum((self.edge if c[1] else self.vertex)[self.root, c[0]].values()))
                    for c in roots])
        a = at(self.root, c)
        return tuple(a[u] for u in self.gchildren)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--stem", action="store_true")
    parser.add_argument("--pin-root", action="store_true")
    parser.add_argument("--enumerate", action="store_true", dest="enumerate_all")
    parser.add_argument("--sample", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    instance = Instance(data["species"], data["gene"], stem=args.stem, pin_root=args.pin_root)
    profile = instance.profile()
    print(json.dumps({"total": sum(profile.values()), "profile": [
        {"duplications": d, "losses": l, "count": n} for (d, l), n in sorted(profile.items())]}))
    if args.enumerate_all:
        for a in instance.enumerate():
            print(json.dumps({"mapping": a, "cost": instance.cost(a)}))
    rng = random.Random(args.seed)
    for _ in range(args.sample):
        a = instance.sample(rng)
        print(json.dumps({"sample": a, "cost": instance.cost(a)}))


if __name__ == "__main__":
    main()
