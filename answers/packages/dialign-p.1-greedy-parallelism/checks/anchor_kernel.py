#!/usr/bin/env python3
"""Literal alignment-constraint kernel and graph-to-anchor reduction.

The feasibility routine uses residue union-find and a quotient DAG.  It does not
know the graph represented by an instance and does not test graph independence.
Coordinates are zero-based internally.  The exported anchor file is one-based.
"""

from __future__ import annotations

import argparse
import json
from collections import deque
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Iterable


@dataclass(frozen=True)
class Anchor:
    sequence1: int
    position1: int
    sequence2: int
    position2: int
    length: int
    weight: int


@dataclass
class Instance:
    names: list[str]
    sequences: list[str]
    anchors: list[Anchor]
    prefix_length: int
    order: list[int]
    n: int
    edges: list[tuple[int, int]]


def build(n: int, edges: Iterable[tuple[int, int]], order=None) -> Instance:
    """A logspace-enumerable construction; this implementation stores its output."""
    if n < 0:
        raise ValueError("n must be nonnegative")
    edge_set = set()
    for a, b in edges:
        if not (0 <= a < n and 0 <= b < n) or a == b:
            raise ValueError("input must be a loopless graph on range(n)")
        edge_set.add(tuple(sorted((a, b))))
    edges = sorted(edge_set)
    order = list(range(n)) if order is None else list(order)
    if sorted(order) != list(range(n)):
        raise ValueError("order must be a vertex permutation")
    names = [name for v in range(n) for name in (f"X_{v}", f"Y_{v}")]
    sequences = ["A"] * (2 * n)
    raw = []
    for a, b in edges:
        for u, v in ((a, b), (b, a)):
            sid = len(sequences)
            names.append(f"E_{u}_{v}")
            sequences.append("AA")
            raw.append((2 * u, 0, sid, 0, 1))
            raw.append((2 * v + 1, 0, sid, 1, 1))
    prefix_length = len(raw)
    for v in order:
        raw.append((2 * v, 0, 2 * v + 1, 0, 1))
    anchors = [Anchor(*row, len(raw) - i) for i, row in enumerate(raw)]
    return Instance(names, sequences, anchors, prefix_length, order, n, edges)


def coordinates(sequences: list[str]):
    offsets = [0]
    for s in sequences:
        offsets.append(offsets[-1] + len(s))
    return offsets


def feasible(sequences: list[str], anchors: Iterable[Anchor]) -> bool:
    """Exact consistency, by equality contraction and strict-order acyclicity."""
    offsets = coordinates(sequences)
    parent = list(range(offsets[-1]))
    size = [1] * len(parent)

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        x, y = find(x), find(y)
        if x != y:
            if size[x] < size[y]:
                x, y = y, x
            parent[y] = x
            size[x] += size[y]

    for anchor in anchors:
        a, i, b, j, length = (anchor.sequence1, anchor.position1,
                              anchor.sequence2, anchor.position2, anchor.length)
        if a == b or not (0 <= a < len(sequences) and 0 <= b < len(sequences)):
            raise ValueError("an anchor must join two distinct input sequences")
        if not (length > 0 and 0 <= i <= len(sequences[a]) - length
                and 0 <= j <= len(sequences[b]) - length):
            raise ValueError("anchor coordinates out of range")
        for k in range(length):
            union(offsets[a] + i + k, offsets[b] + j + k)
    roots = {find(x) for x in range(len(parent))}
    out = {r: set() for r in roots}
    indegree = {r: 0 for r in roots}
    for s, start in enumerate(offsets[:-1]):
        for p in range(len(sequences[s]) - 1):
            a, b = find(start + p), find(start + p + 1)
            if a == b:
                return False
            if b not in out[a]:
                out[a].add(b)
                indegree[b] += 1
    queue = deque(r for r in roots if not indegree[r])
    removed = 0
    while queue:
        r = queue.popleft()
        removed += 1
        for t in out[r]:
            indegree[t] -= 1
            if not indegree[t]:
                queue.append(t)
    return removed == len(roots)


def greedy(instance: Instance) -> tuple[list[bool], list[Anchor]]:
    accepted = []
    decisions = []
    for anchor in sorted(instance.anchors, key=lambda a: -a.weight):
        take = feasible(instance.sequences, accepted + [anchor])
        decisions.append(take)
        if take:
            accepted.append(anchor)
    return decisions, accepted


def _probe(job):
    sequences, prefix, block = job
    return feasible(sequences, prefix + block)


def greedy_runs(instance: Instance, map_jobs=map):
    """Return greedy decisions, accepted anchors and synchronous feasibility rounds.

    Pass a pool's ordered map method for parallel probes. All jobs within
    one round use the same accepted prefix. Stable priority order breaks ties.
    """
    ordered = sorted(instance.anchors, key=lambda a: -a.weight)
    accepted, decisions = [], []
    rounds = 0
    while len(decisions) < len(ordered):
        rest = ordered[len(decisions):]
        take = not decisions or not decisions[-1]
        blocks = (rest[:k+1] if take else [a] for k, a in enumerate(rest))
        jobs = ((instance.sequences, accepted, b) for b in blocks)
        answers = list(map_jobs(_probe, jobs))
        rounds += 1
        end = next((k for k, ok in enumerate(answers) if ok != take), len(rest))
        assert end > 0
        decisions.extend([take]*end)
        if take:
            accepted.extend(rest[:end])
    return decisions, accepted, rounds


def export(instance: Instance, destination: Path):
    destination.mkdir(parents=True, exist_ok=True)
    fasta = "".join(f">{name}\n{seq}\n" for name, seq in
                    zip(instance.names, instance.sequences))
    (destination / "sequences.fasta").write_text(fasta)
    # DIALIGN's documented six coordinates/priority fields, all one-based here.
    rows = [f"{a.sequence1 + 1} {a.sequence2 + 1} {a.position1 + 1} "
            f"{a.position2 + 1} {a.length} {a.weight}\n" for a in instance.anchors]
    (destination / "anchors.txt").write_text("".join(rows))
    decisions, _ = greedy(instance)
    metadata = asdict(instance)
    metadata["decisions"] = decisions
    metadata["selected_vertices"] = [v for v, take in
        zip(instance.order, decisions[instance.prefix_length:]) if take]
    metadata["note"] = ("Anchor format follows the six documented fields; "
        "no particular DIALIGN binary or file loader was executed.")
    (destination / "instance.json").write_text(json.dumps(metadata, indent=2) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help='JSON with n, edges, optional order')
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    export(build(data["n"], data["edges"], data.get("order")), args.output)


if __name__ == "__main__":
    main()
