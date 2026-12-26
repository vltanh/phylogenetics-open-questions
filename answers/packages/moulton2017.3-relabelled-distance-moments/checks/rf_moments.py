#!/usr/bin/env python3
"""Exact multiset-RF moments under uniform taxon relabelling; standard library only.

Input: {"taxa": [...], "networks": [{"edges": [[u,v],...],
          "leaves": {"vertex": "taxon",...}}, ...]}.
Two or more networks are accepted; histograms are reused for every pair.
All vertices contribute clusters, including repeated clusters. Raw RF is the
full multiset symmetric difference used by Moulton--Oldman--Wu (2017).
"""
from __future__ import annotations

import argparse
from collections import Counter, deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
import json
from math import comb
from pathlib import Path


def graph_clusters(taxa: list[str], network: dict) -> Counter[int]:
    """Validate a rooted leaf-labelled DAG and compute all hardwired clusters."""
    if len(set(taxa)) != len(taxa):
        raise ValueError("Taxon labels must be unique")
    leaves = {str(v): label for v, label in network["leaves"].items()}
    if len(leaves) != len(taxa) or set(leaves.values()) != set(taxa):
        raise ValueError("Leaves must label each taxon exactly once")
    edges = [(str(u), str(v)) for u, v in network["edges"]]
    if len(set(edges)) != len(edges) or any(u == v for u, v in edges):
        raise ValueError("The digraph must be simple and loop-free")
    vertices = set(leaves) | {v for edge in edges for v in edge}
    if not vertices:
        raise ValueError("The network must be nonempty")
    children = {v: [] for v in vertices}
    degree = Counter({v: 0 for v in vertices})
    for u, v in edges:
        children[u].append(v)
        degree[v] += 1
    roots = [v for v in vertices if degree[v] == 0]
    if len(roots) != 1:
        raise ValueError("Exactly one root is required")
    if {v for v in vertices if not children[v]} != set(leaves):
        raise ValueError("The labelled vertices must be exactly the sinks")
    queue = deque(roots)
    order = []
    while queue:
        v = queue.popleft()
        order.append(v)
        for w in children[v]:
            degree[w] -= 1
            if degree[w] == 0:
                queue.append(w)
    if len(order) != len(vertices):
        raise ValueError("A directed cycle is present")
    index = {x: i for i, x in enumerate(taxa)}
    masks: dict[str, int] = {}
    for v in reversed(order):
        mask = (1 << index[leaves[v]]) if v in leaves else 0
        for w in children[v]:
            mask |= masks[w]
        masks[v] = mask
    return Counter(masks.values())


@dataclass
class Profile:
    n: int
    mass: int
    clusters: Counter[int]
    single: Counter[tuple[int, int]]
    pairs: Counter[tuple[int, int, int, int, int]]


def prepare(n: int, clusters: Counter[int]) -> Profile:
    """Use zero-based copy levels; sparse pair histograms cost M**2 entries."""
    if n < 0 or any(a < 0 or a >= 1 << n or m < 0 or int(m) != m
                    for a, m in clusters.items()):
        raise ValueError("Invalid cluster mask or multiplicity")
    clusters = Counter({a: int(m) for a, m in clusters.items() if m})
    features = [(a, k, a.bit_count()) for a, m in clusters.items()
                for k in range(m)]
    single = Counter((k, size) for _, k, size in features)
    pairs: Counter[tuple[int, int, int, int, int]] = Counter()
    # Compute the intersection once per pair of distinct masks; repeated levels
    # remain distinct features, exactly as required for multiset intersection.
    for a, ma in clusters.items():
        sa = a.bit_count()
        for b, mb in clusters.items():
            sb, intersection = b.bit_count(), (a & b).bit_count()
            for k in range(ma):
                for ell in range(mb):
                    pairs[k, ell, sa, sb, intersection] += 1
    return Profile(n, len(features), clusters, single, pairs)


def raw_rf(a: Counter[int], b: Counter[int]) -> int:
    return sum(abs(a[x] - b[x]) for x in a.keys() | b.keys())


def moments(a: Profile, b: Profile) -> dict[str, Fraction | int]:
    if a.n != b.n:
        raise ValueError("Common taxon set required")
    n = a.n
    s1 = sum((Fraction(count * b.single[key], comb(n, key[1]))
              for key, count in a.single.items() if b.single[key]), Fraction())
    s2 = Fraction()
    for key, count in a.pairs.items():
        if not b.pairs[key]:
            continue
        _, _, sa, sb, intersection = key
        orbit = comb(n, sa) * comb(sa, intersection) * comb(n-sa, sb-intersection)
        s2 += Fraction(count * b.pairs[key], orbit)
    mean = a.mass + b.mass - 2*s1
    variance = 4*(s2 - s1*s1)
    if variance < 0:
        raise AssertionError("Negative exact variance")
    return {"mean": mean, "variance": variance,
            "overlap_mean": s1, "overlap_second_moment": s2,
            "observed": raw_rf(a.clusters, b.clusters)}


def encode_fraction(x):
    if isinstance(x, Fraction):
        try:
            decimal = float(x)
        except OverflowError:
            decimal = None
        return {"exact": str(x), "decimal": decimal}
    return x


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--scale", type=Fraction, default=Fraction(1),
                        help="Multiply raw distances by this fixed scale (e.g. 1/2)")
    args = parser.parse_args()
    if args.scale <= 0:
        parser.error("scale must be positive")
    data = json.loads(args.input.read_text())
    taxa = data["taxa"]
    profiles = [prepare(len(taxa), graph_clusters(taxa, net)) for net in data["networks"]]
    result = {"law": "Uniform relative taxon permutation; fixed input network shapes",
              "scale": str(args.scale), "networks": [], "pairs": []}
    for p in profiles:
        result["networks"].append({"vertices": p.mass, "distinct_clusters": len(p.clusters),
            "first_keys": len(p.single), "second_keys": len(p.pairs)})
    for i, j in combinations(range(len(profiles)), 2):
        m = moments(profiles[i], profiles[j])
        m["mean"] *= args.scale
        m["variance"] *= args.scale**2
        m["observed"] *= args.scale
        result["pairs"].append({"i": i, "j": j, **{k: encode_fraction(v) for k, v in m.items()}})
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
