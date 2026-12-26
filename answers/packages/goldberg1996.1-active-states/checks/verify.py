#!/usr/bin/env python3
"""Finite checks for the active-state construction and the boundary examples."""

from collections import Counter, deque
from itertools import combinations, product
import json
from pathlib import Path
import random
import re


class Partition:
    def __init__(self, vertices):
        self.parent = dict.fromkeys(vertices)
        for v in self.parent:
            self.parent[v] = v

    def root(self, v):
        while self.parent[v] != v:
            v = self.parent[v]
        return v

    def join(self, a, b):
        a, b = self.root(a), self.root(b)
        if a == b:
            return False
        self.parent[a] = b
        return True


def is_tree(vertices, edges):
    partition = Partition(vertices)
    return len(edges) == len(vertices)-1 and all(partition.join(a, b) for a, b in edges)


def state_components(labels, edges):
    k = len(next(iter(labels.values())))
    output = {}
    for i in range(k):
        partition = Partition(labels)
        for a, b in edges:
            if labels[a][i] == labels[b][i]:
                partition.join(a, b)
        counted = {(labels[v][i], partition.root(v)) for v in labels}
        output[i] = Counter(value for value, _ in counted)
    return output


def blocks(rows, limit):
    groups = {}
    for row in rows:
        for j, value in enumerate(row):
            groups.setdefault((j, value), set()).add(row)
    return {key: b for key, b in groups.items() if len(b) > limit}


def reduce_components(rows, limit):
    active = blocks(rows, limit)
    part = Partition(rows)
    for b in active.values():
        v = next(iter(b))
        for w in b:
            part.join(v, w)
    output = {}
    for row in rows:
        panel = output.setdefault(part.root(row), {})
        signature = tuple(value if (j, value) in active else None for j, value in enumerate(row))
        panel.setdefault(signature, []).append(row)
    return output


def lift_column(edges, abstract, seeds):
    """Fill one wildcard-labelled column, leaving active labels intact."""
    adjacency = {v: [] for v in abstract}
    for a, b in edges:
        adjacency[a].append(b)
        adjacency[b].append(a)
    wild = {v for v, value in abstract.items() if value is None}
    labels = {v: value for v, value in abstract.items() if value is not None}
    while wild:
        start = min(wild)
        group = {start}
        pending = [start]
        while pending:
            v = pending.pop()
            for w in adjacency[v]:
                if w in wild and w not in group:
                    group.add(w)
                    pending.append(w)
        wild -= group
        sources = sorted(group & seeds.keys())
        if sources:
            nearest = deque(sources)
            labels.update((v, seeds[v]) for v in sources)
            while nearest:
                v = nearest.popleft()
                for w in adjacency[v]:
                    if w in group and w not in labels:
                        labels[w] = labels[v]
                        nearest.append(w)
        else:
            neighbor = next(w for v in group for w in adjacency[v] if w not in group)
            labels.update((v, labels[neighbor]) for v in group)
    return labels


def check_compression():
    rng = random.Random(338)
    count = 0
    for _ in range(360):
        rows = set(tuple(rng.randrange(4) for _ in range(3))
                   for _ in range(rng.randrange(3, 30)))
        active = blocks(rows, 2)
        panels = reduce_components(rows, 2)
        assert sum(len(v) for panel in panels.values() for v in panel.values()) == len(rows)
        for panel in panels.values():
            active_here = {(i, state) for row in panel for i, state in enumerate(row) if state is not None}
            assert len(panel) <= 2**len(active_here)
            for i, state in active_here:
                assert set(row for sig, members in panel.items() if sig[i] == state for row in members) == active[i, state]
        # Exercise wildcard filling including optional unseeded wildcard regions.
        n = 12
        edges = [(v, rng.randrange(v)) for v in range(1, n)]
        abstract = {v: rng.choice((None, None, "A", "B")) for v in range(n)}
        seeds = {v: rng.choice(("u", "v", "w")) for v in abstract if abstract[v] is None and rng.choice((True, False))}
        if not seeds and all(v is None for v in abstract.values()):
            seeds[0] = "u"
        filled = lift_column(edges, abstract, seeds)
        before = state_components({i: (v,) for i, v in abstract.items()}, edges)[0]
        after = state_components({i: (v,) for i, v in filled.items()}, edges)[0]
        assert all(filled[v] == label for v, label in seeds.items())
        assert all(after[a] <= before[a] for a in ("A", "B"))
        assert all(after[a] <= Counter(seeds.values())[a] for a in ("u", "v", "w"))
        count += 1
    print(f"{count} signature reductions and wildcard extensions checked")


def hall(rows, groups, limit, fixed=None):
    entries = list(groups.values())
    for bits in product((False, True), repeat=len(entries)):
        chosen = [b for b, enabled in zip(entries, bits) if enabled]
        partition = Partition(rows)
        if fixed:
            partition.join(*fixed)
        rank = sum(partition.join(a, c) for b in chosen for a, c in combinations(b, 2))
        demand = sum(len(b)-limit-int(bool(fixed) and set(fixed) <= b) for b in chosen)
        if demand > rank:
            return False
    return True


def check_matroid():
    rows = set(("000", "001", "010", "101", "110", "111"))
    active = blocks(rows, 2)
    assert all(len(b) == 3 for b in active.values())
    assert not hall(rows, active, 2)
    assert hall(rows, active, 2, ("000", "001"))
    rng = random.Random(144)
    success = 0
    for _ in range(1200):
        rows = set(tuple(rng.randrange(4) for _ in range(3)) for _ in range(rng.randrange(5, 13)))
        b = max(Counter((i,a) for row in rows for i,a in enumerate(row)).values())
        if 3*(b-3)<b:
            assert hall(rows, blocks(rows, 3), 3)
            success += 1
    print(f"Shared-pair contraction and {success} strict-frequency systems checked")


def check_latin():
    rows = {f"{i}{j}{(i+j)%3}" for i, j in product(range(3), repeat=2)}
    pairs = [("001", row) for row in ("000", "011", "101")]
    pairs += [
        ("101", "112"), ("202", "210"), ("011", "210"),
        ("022", "221"), ("000", "120"), ("022", "112"),
    ]
    verts = rows | {"001"}
    assert is_tree(verts, pairs)
    assert max(n for col in state_components({v: tuple(v) for v in verts}, pairs).values() for n in col.values()) == 2
    assert all(sum(x == y for x,y in zip(a,b)) <= 1 for a,b in combinations(rows,2))
    assert not hall(rows, blocks(rows, 2), 2)
    print("The nine-species Latin-square witness has phylogenetic number at most two")


def metadata_check():
    lean = Path(__file__).resolve().parents[1] / "lean"
    name = "ActivePhylogeny"
    pal = lean / "palomar" / name
    sources = [lean / name / "Main.lean", pal / "Challenge.lean", pal / "Solution.lean"]
    pattern = r"^theorem (\w+)([\s\S]*?)(?= :=)"
    signatures = [dict(re.findall(pattern, path.read_text(), re.M)) for path in sources]
    assert signatures[0] == signatures[1] == signatures[2]
    expected = json.loads((pal / "comparator.json").read_text())["theorem_names"]
    assert set(signatures[0]) == {target.split(".")[-1] for target in expected}
    print(f"{len(expected)} matching Lean statements checked")


if __name__ == "__main__":
    check_compression()
    check_matroid()
    check_latin()
    metadata_check()
