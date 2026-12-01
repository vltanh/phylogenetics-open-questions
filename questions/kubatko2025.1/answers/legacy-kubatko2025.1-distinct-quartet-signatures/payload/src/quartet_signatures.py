#!/usr/bin/env python3
"""Distinct symbolic quartet likelihood signatures of a rooted binary tree.

No scientific dependencies. Node identities, not coincident numerical ages,
define the classes, so the classes remain valid during age optimization.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import combinations, product
import json
from math import comb
import re
from typing import Iterator


@dataclass(eq=False)
class Node:
    name: str = ""
    left: Node | None = None
    right: Node | None = None
    uid: int = -1
    start: int = 0
    stop: int = 0
    depth: int = 0
    mass: int = 0

    @property
    def leaf(self) -> bool:
        return self.left is None


def parse_newick(text: str) -> Node:
    """Parse a rooted, fully binary Newick tree; lengths/supports are ignored."""
    tokens = re.findall(r"'(?:[^']|'')*'|[(),:;]|[^(),:;\s]+", text)
    pos = 0

    def parse() -> Node:
        nonlocal pos
        if pos >= len(tokens):
            raise ValueError("unexpected end of Newick")
        if tokens[pos] == "(":
            pos += 1
            left = parse()
            if pos >= len(tokens) or tokens[pos] != ",":
                raise ValueError("each internal node must have two children")
            pos += 1
            right = parse()
            if pos >= len(tokens) or tokens[pos] != ")":
                raise ValueError("each internal node must have exactly two children")
            pos += 1
            node = Node(left=left, right=right)
            if pos < len(tokens) and tokens[pos] not in {",", ")", ":", ";"}:
                pos += 1  # Internal support/name is not a speciation parameter ID.
        else:
            token = tokens[pos]
            if token in {",", ")", ":", ";"}:
                raise ValueError("expected a leaf name")
            pos += 1
            name = token[1:-1].replace("''", "'") if token.startswith("'") else token
            node = Node(name=name)
        if pos < len(tokens) and tokens[pos] == ":":
            pos += 1
            if pos >= len(tokens):
                raise ValueError("missing branch length")
            float(tokens[pos])
            pos += 1
        return node

    root = parse()
    if pos < len(tokens) and tokens[pos] == ";":
        pos += 1
    if pos != len(tokens):
        raise ValueError("unexpected trailing Newick tokens")
    return root


class IndexedTree:
    def __init__(self, root: Node, samples: dict[str, int] | None = None):
        self.root = root
        self.nodes: list[Node] = []
        self.internal: list[Node] = []
        self.leaves: dict[str, Node] = {}
        samples = samples or {}

        def visit(node: Node, depth: int) -> None:
            node.uid = len(self.nodes)
            node.depth = depth
            self.nodes.append(node)
            node.start = len(self.internal)
            if node.leaf:
                if node.name in self.leaves:
                    raise ValueError("leaf names must be unique")
                self.leaves[node.name] = node
                node.mass = samples.get(node.name, 1)
                if not isinstance(node.mass, int) or isinstance(node.mass, bool) or node.mass <= 0:
                    raise ValueError("each species must have a positive integer sample count")
            else:
                self.internal.append(node)
                visit(node.left, depth + 1)
                visit(node.right, depth + 1)
                node.mass = node.left.mass + node.right.mass
            node.stop = len(self.internal)

        visit(root, 0)
        if set(samples) - self.leaves.keys():
            raise ValueError("sample counts mention species absent from the tree")

    def count(self) -> int:
        m = len(self.internal)
        return comb(m, 2) + sum(comb(v.depth, 2) - v.depth for v in self.internal)

    @staticmethod
    def off_path(ancestor: Node, descendant: Node) -> Node:
        if ancestor.left.start <= descendant.start < ancestor.left.stop:
            return ancestor.right
        return ancestor.left

    def signatures(self) -> Iterator[dict]:
        """O(n+U) enumeration; each record has four disjoint subtree slots."""
        for root in self.internal:
            for i in range(root.left.start, root.left.stop):
                v = self.internal[i]
                for j in range(root.right.start, root.right.stop):
                    w = self.internal[j]
                    slots = (v.left, v.right, w.left, w.right)
                    yield self.record("B", root, v, w, slots)

        def chains(node: Node, ancestors: list[Node]) -> Iterator[dict]:
            if node.leaf:
                return
            for u, v in combinations(ancestors, 2):
                slots = (self.off_path(u, v), self.off_path(v, node), node.left, node.right)
                yield self.record("C", u, v, node, slots)
            ancestors.append(node)
            yield from chains(node.left, ancestors)
            yield from chains(node.right, ancestors)
            ancestors.pop()

        yield from chains(self.root, [])

    @staticmethod
    def record(kind: str, u: Node, v: Node, w: Node, slots: tuple[Node, ...]) -> dict:
        multiplicity = 1
        for node in slots:
            multiplicity *= node.mass
        return {"key": (kind, u.uid, v.uid, w.uid),
                "slots": tuple(node.uid for node in slots), "multiplicity": multiplicity}


def equality_pattern(values: tuple[int, ...]) -> str:
    seen: dict[int, int] = {}
    result = []
    for value in values:
        if value not in seen:
            seen[value] = len(seen)
        result.append(str(seen[value]))
    return "".join(result)


BASE_TUPLES = tuple(product(range(4), repeat=4))
PATTERN_OF = tuple(equality_pattern(x) for x in BASE_TUPLES)
PATTERNS = tuple(sorted(set(PATTERN_OF)))


def aggregate_patterns(tree: IndexedTree, alignment: dict[str, list[str]],
                       records: list[dict]) -> list[dict[str, int]]:
    """Pool all 15 JC equality-pattern counts without enumerating quartets.

    Each species maps to its sampled sequences. Only A,C,G,T are accepted;
    all sequences must have the same length. Slots are canonical per signature:
    balanced (first cherry, second cherry), caterpillar (outer, middle, cherry).
    """
    if set(alignment) != set(tree.leaves):
        raise ValueError("alignment must include exactly the species in the tree")
    lengths = set()
    encoded = {}
    for name, strings in alignment.items():
        if not isinstance(strings, list) or len(strings) != tree.leaves[name].mass:
            raise ValueError("alignment sample counts do not match tree weights")
        encoded[name] = []
        for sequence in strings:
            lengths.add(len(sequence))
            try:
                encoded[name].append(["ACGT".index(base) for base in sequence.upper()])
            except ValueError as exc:
                raise ValueError("only unambiguous A,C,G,T sequences are supported") from exc
    if len(lengths) != 1:
        raise ValueError("all sequences must have equal length")
    totals = [{pattern: 0 for pattern in PATTERNS} for _ in records]
    for site in range(next(iter(lengths))):
        counts = [[0] * 4 for _ in tree.nodes]
        for name, node in tree.leaves.items():
            for sequence in encoded[name]:
                counts[node.uid][sequence[site]] += 1
        for node in reversed(tree.internal):
            counts[node.uid] = [a + b for a, b in zip(counts[node.left.uid], counts[node.right.uid])]
        for record, total in zip(records, totals):
            slot_counts = [counts[uid] for uid in record["slots"]]
            for bases, pattern in zip(BASE_TUPLES, PATTERN_OF):
                contribution = 1
                for row, base in zip(slot_counts, bases):
                    contribution *= row[base]
                total[pattern] += contribution
    return totals


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--newick", required=True)
    parser.add_argument("--samples", help="JSON file: species -> number of sampled sequences")
    parser.add_argument("--alignment-json", help="JSON file: species -> list of ACGT sequences")
    parser.add_argument("--enumerate", action="store_true")
    args = parser.parse_args()
    samples = json.load(open(args.samples)) if args.samples else None
    alignment = json.load(open(args.alignment_json)) if args.alignment_json else None
    if alignment is not None:
        inferred = {name: len(sequences) for name, sequences in alignment.items()}
        if samples is not None and samples != inferred:
            parser.error("--samples disagrees with alignment counts")
        samples = inferred
    tree = IndexedTree(parse_newick(args.newick), samples)
    result = {"species": len(tree.leaves), "internal_nodes": len(tree.internal),
              "unique_signatures": tree.count(), "status": "symbolic node-parameter classes"}
    if args.enumerate or alignment is not None:
        records = list(tree.signatures())
        if alignment is not None:
            for record, counts in zip(records, aggregate_patterns(tree, alignment, records)):
                record["pattern_counts"] = counts
        result["signatures"] = records
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
