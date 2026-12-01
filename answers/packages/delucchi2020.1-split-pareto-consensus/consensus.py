#!/usr/bin/env python3
"""Associative split-Pareto consensus of rooted, unweighted Newick trees.

Usage: python consensus.py '((a,b),c,d);' '(a,b,(c,d));'
The returned topology is independent of the input order and repetitions.
Taxon labels must be unique, nonempty, and contain no Newick punctuation.
"""
from __future__ import annotations
import argparse
from collections import Counter
import json
import re
from typing import Iterable


def parse_newick(text: str) -> frozenset[frozenset[str]]:
    tokens = re.findall(r"[(),;]|[^(),;\s]+", text)
    pos, seen, clusters = 0, set(), set()

    def subtree():
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("Unexpected end of Newick tree")
        if tokens[pos] != "(":
            label = tokens[pos]
            pos += 1
            if label in "),;" or any(c in label for c in ":'\""):
                raise ValueError("Use unweighted trees with plain, unquoted labels")
            if label in seen:
                raise ValueError(f"Repeated taxon: {label}")
            seen.add(label)
            clade = frozenset((label,))
        else:
            pos += 1
            children = [subtree()]
            while pos < len(tokens) and tokens[pos] == ",":
                pos += 1
                children.append(subtree())
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError("Unclosed internal node")
            pos += 1
            if len(children) < 2:
                raise ValueError("Every internal node must have at least two children")
            clade = frozenset().union(*children)
        clusters.add(clade)
        return clade

    subtree()
    if pos < len(tokens) and tokens[pos] == ";":
        pos += 1
    if pos != len(tokens):
        raise ValueError("Unexpected tokens after the tree")
    return frozenset(clusters)


def validate_hierarchy(h: frozenset[int], n: int) -> None:
    full = (1 << n) - 1
    if n < 1 or full not in h or 0 in h:
        raise ValueError("A hierarchy needs a nonempty full cluster and excludes empty")
    if not all(1 << i in h for i in range(n)):
        raise ValueError("Missing singleton cluster")
    if any(c < 1 or c > full for c in h):
        raise ValueError("Cluster outside the taxon set")
    if any(a & b not in (0, a, b) for a in h for b in h):
        raise ValueError("Clusters are not laminar")


def consensus_masks(profile: Iterable[frozenset[int]], n: int) -> frozenset[int]:
    """Compute the formula from cluster frequencies, deduplicating split keys per tree.

    Inputs are valid hierarchies on the fixed n taxa. Full/empty support is
    allowed internally; empty can never be selected because it never occurs.
    """
    full = (1 << n) - 1
    clusters, splits, count = Counter(), Counter(), 0
    for h in profile:
        count += 1
        clusters.update(h)
        splits.update({min(c, full ^ c) for c in h})
    if not count:
        raise ValueError("A consensus profile must be nonempty")
    return frozenset(c for c, frequency in clusters.items()
                     if frequency == count or
                     (2 * c.bit_count() <= n and
                      splits[min(c, full ^ c)] == count))


def incremental_consensus_masks(profile: Iterable[frozenset[int]], n: int) -> frozenset[int]:
    """Keep only the current hierarchy; the batching theorem proves exact equivalence."""
    iterator = iter(profile)
    try:
        current = next(iterator)
    except StopIteration:
        raise ValueError("A consensus profile must be nonempty") from None
    for hierarchy in iterator:
        current = consensus_masks((current, hierarchy), n)
    return current


def to_newick(h: frozenset[int], labels: list[str]) -> str:
    """Reconstruct the hierarchy's inclusion tree; no root choice is discarded."""
    n, full = len(labels), (1 << len(labels)) - 1
    validate_hierarchy(h, n)
    children = {c: [] for c in h}
    for c in h:
        if c == full:
            continue
        parent = min((d for d in h if d != c and c & d == c), key=int.bit_count)
        children[parent].append(c)

    def render(c):
        if c & (c - 1) == 0:
            return labels[c.bit_length() - 1]
        return "(" + ",".join(sorted(render(d) for d in children[c])) + ")"
    return render(full) + ";"


def consensus_newick(trees: Iterable[str]) -> dict:
    parsed = [parse_newick(text) for text in trees]
    if not parsed:
        raise ValueError("A consensus profile must be nonempty")
    leaves = max(parsed[0], key=len)
    if any(max(h, key=len) != leaves for h in parsed):
        raise ValueError("All trees must have the same taxon set")
    labels = sorted(leaves)
    index = {name: i for i, name in enumerate(labels)}
    profile = [frozenset(sum(1 << index[x] for x in c) for c in h) for h in parsed]
    result = consensus_masks(profile, len(labels))
    return {"newick": to_newick(result, labels), "taxa": labels,
            "clusters": [[labels[i] for i in range(len(labels)) if c >> i & 1]
                         for c in sorted(result, key=lambda c: (c.bit_count(), c))],
            "input_trees": len(parsed)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trees", nargs="+", help="Rooted unweighted Newick trees")
    args = parser.parse_args()
    try:
        print(json.dumps(consensus_newick(args.trees), indent=2))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
