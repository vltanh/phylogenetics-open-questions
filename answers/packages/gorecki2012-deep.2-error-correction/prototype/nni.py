#!/usr/bin/env python3
"""All root-optimized one-NNI corrections for a fixed rooted species tree.

Exact integer scores. Euler-tour sparse-table LCA: O(m log m) preprocessing,
O(n) subsequent operations and storage for a gene tree with n leaves.
The input's top-level gene root is suppressed; its location is not constrained.
"""
from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any

Nested = Any


def build(tree: Nested) -> tuple[dict[int, list[int]], dict[int, str], int]:
    """Build an occurrence-labeled rooted binary tree without recursive calls."""
    adj: dict[int, list[int]] = {}
    labels: dict[int, str] = {}
    stack = [(tree, None)]
    while stack:
        item, parent = stack.pop()
        u = len(adj)
        adj[u] = []
        if parent is not None:
            adj[u].append(parent)
            adj[parent].append(u)
        if isinstance(item, str):
            labels[u] = item
        elif isinstance(item, (list, tuple)) and len(item) == 2:
            stack.append((item[1], u))
            stack.append((item[0], u))
        else:
            raise ValueError("each tree is a species-name string or a binary pair")
    return adj, labels, 0


def unroot(tree: Nested) -> tuple[dict[int, list[int]], dict[int, str]]:
    adj, labels, root = build(tree)
    if root in labels:
        raise ValueError("the unrooted gene tree needs at least two leaves")
    a, b = adj[root]
    adj[a].remove(root)
    adj[b].remove(root)
    adj[a].append(b)
    adj[b].append(a)
    del adj[root]
    return adj, labels


def traversal(adj: dict[int, list[int]], root: int):
    parent = {root: -1}
    order = [root]
    for u in order:
        for v in adj[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)
    return parent, order


class Species:
    """Constant-query-time LCA, using exact combinatorial branch lengths."""

    def __init__(self, tree: Nested):
        self.adj, labels, self.root = build(tree)
        if len(set(labels.values())) != len(labels):
            raise ValueError("species labels must be distinct")
        self.label_node = {s: u for u, s in labels.items()}
        parent, order = traversal(self.adj, self.root)
        self.parent = parent
        self.order = order
        self.depth = {self.root: 0}
        for u in order[1:]:
            self.depth[u] = self.depth[parent[u]] + 1
        self.first: dict[int, int] = {}
        tour = []
        stack = [(self.root, 0)]
        while stack:
            u, child_idx = stack[-1]
            if child_idx == 0:
                self.first[u] = len(tour)
                tour.append(u)
            children = [v for v in self.adj[u] if v != parent[u]]
            if child_idx < len(children):
                stack[-1] = (u, child_idx + 1)
                stack.append((children[child_idx], 0))
            else:
                stack.pop()
                if stack:
                    tour.append(stack[-1][0])
        self.table = [tour]
        span = 2
        while span <= len(tour):
            prev = self.table[-1]
            half = span // 2
            self.table.append([
                min((prev[i], prev[i + half]), key=self.depth.__getitem__)
                for i in range(len(tour) - span + 1)
            ])
            span *= 2
        self.queries = 0

    def lca(self, u: int, v: int) -> int:
        self.queries += 1
        i, j = sorted((self.first[u], self.first[v]))
        k = (j - i + 1).bit_length() - 1
        return min((self.table[k][i], self.table[k][j - (1 << k) + 1]),
                   key=self.depth.__getitem__)

    def combine(self, x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
        a, ca = x
        b, cb = y
        z = self.lca(a, b)
        return z, ca + cb + self.depth[a] + self.depth[b] - 2 * self.depth[z]

    def sample_offset(self, labels) -> int:
        """Number of occupied species edges; independent of gene shape/root."""
        present = {self.label_node[s] for s in labels}
        count = {u: int(u in present) for u in self.adj}
        for u in reversed(self.order[1:]):
            count[self.parent[u]] += count[u]
        mrca = max((u for u in self.adj if count[u] == len(present)),
                   key=self.depth.__getitem__)
        return sum(count[u] > 0 and self.depth[u] > self.depth[mrca] for u in self.adj)


@dataclass(frozen=True)
class Candidate:
    central_edge: tuple[int, int] | None
    swapped_arms: tuple[int, int] | None
    root_edge: tuple[int, int]
    raw_score: int
    penalty: int = 0

    @property
    def objective(self) -> int:
        return self.raw_score + self.penalty

    def record(self) -> dict[str, Any]:
        return {"central_edge": self.central_edge,
                "swapped_arms": self.swapped_arms,
                "root_edge": self.root_edge, "raw_dc": self.raw_score,
                "penalty": self.penalty, "objective": self.objective}


def all_corrections(species: Species, adj: dict[int, list[int]], labels: dict[int, str],
                    weak_edges: set[frozenset[int]] | None = None,
                    penalties: dict[frozenset[int], int] | None = None):
    """Return the unchanged optimum and every allowed one-NNI optimum.

    ``weak_edges`` restricts which original internal edge may be changed.
    A nonnegative integer penalty may be specified for either NNI at that edge.
    The returned root edge is an edge of the corrected graph, including when
    the optimal root lies on an attachment edge moved by the interchange.
    """
    if not set(labels.values()) <= species.label_node.keys():
        raise ValueError("every gene label must occur in the species tree")
    if penalties is None:
        penalties = {}
    if any(not isinstance(x, int) or x < 0 for x in penalties.values()):
        raise ValueError("penalties must be nonnegative integers")
    root = next(iter(adj))
    parent, order = traversal(adj, root)
    message: dict[tuple[int, int], tuple[int, int]] = {}

    def make_message(u: int, v: int):
        if u in labels:
            message[u, v] = (species.label_node[labels[u]], 0)
        else:
            x, y = (w for w in adj[u] if w != v)
            message[u, v] = species.combine(message[x, u], message[y, u])

    for u in reversed(order[1:]):
        make_message(u, parent[u])
    for u in order:
        for v in adj[u]:
            if parent.get(v) == u:
                make_message(u, v)

    edge_scores = {}
    for u in order:
        for v in adj[u]:
            if u < v:
                edge_scores[u, v] = species.combine(message[u, v], message[v, u])[1]

    # Each message contains a minimum over the boundary edge AND that side.
    minima: dict[tuple[int, int], tuple[int, tuple[int, int]]] = {}

    def make_minimum(u: int, v: int):
        edge = tuple(sorted((u, v)))
        options = [(edge_scores[edge], edge)]
        options += [minima[w, u] for w in adj[u] if w != v]
        minima[u, v] = min(options)

    for u in reversed(order[1:]):
        make_minimum(u, parent[u])
    for u in order:
        for v in adj[u]:
            if parent.get(v) == u:
                make_minimum(u, v)

    best_edge = min(edge_scores, key=lambda e: (edge_scores[e], e))
    candidates = [Candidate(None, None, best_edge, edge_scores[best_edge])]
    for u, v in edge_scores:
        if u in labels or v in labels:
            continue
        key = frozenset((u, v))
        if weak_edges is not None and key not in weak_edges:
            continue
        a, b = (w for w in adj[u] if w != v)
        c, d = (w for w in adj[v] if w != u)
        # Keeping a at u, exchange b with each of c and d.
        for moved, still in [(c, d), (d, c)]:
            arms = [a, moved, b, still]
            old_centres = [u, v, u, v]
            new_centres = [u, u, v, v]
            A, C, B, D = [message[x, p] for x, p in zip(arms, old_centres)]
            AC = species.combine(A, C)
            BD = species.combine(B, D)
            new_central = species.combine(AC, BD)[1]
            outside = [species.combine(C, BD), species.combine(A, BD),
                       species.combine(D, AC), species.combine(B, AC)]
            options = [(new_central, (u, v))]
            for x, old, new, ext in zip(arms, old_centres, new_centres, outside):
                baseline, witness = minima[x, old]
                delta = ext[1] - message[old, x][1]
                if frozenset(witness) == frozenset((x, old)):
                    witness = tuple(sorted((x, new)))
                options.append((baseline + delta, witness))
            score, witness = min(options)
            candidates.append(Candidate((u, v), (b, moved), witness, score,
                                        penalties.get(key, 0)))
    return candidates, edge_scores, minima


def apply_candidate(adj: dict[int, list[int]], candidate: Candidate):
    result = {u: list(vs) for u, vs in adj.items()}
    if candidate.central_edge is not None:
        u, v = candidate.central_edge
        b, c = candidate.swapped_arms
        result[u].remove(b)
        result[b].remove(u)
        result[v].remove(c)
        result[c].remove(v)
        result[u].append(c)
        result[c].append(u)
        result[v].append(b)
        result[b].append(v)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, help="JSON with species_tree and gene_tree")
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    species = Species(data["species_tree"])
    adj, labels = unroot(data["gene_tree"])
    weak = data.get("weak_edges")
    weak = None if weak is None else {frozenset(e) for e in weak}
    penalties = {frozenset(p["edge"]): p["cost"] for p in data.get("penalties", [])}
    candidates, _, _ = all_corrections(species, adj, labels, weak, penalties)
    best = min(candidates, key=lambda c: c.objective)
    offset = species.sample_offset(labels.values())
    def record(c):
        return dict(c.record(), extra_lineages=c.raw_score - offset,
                    penalized_extra_lineages=c.objective - offset)
    print(json.dumps({"score_convention": "sum of sibling-LCA path lengths",
                      "gene_leaves": len(labels), "lca_queries": species.queries,
                      "sample_offset": offset,
                      "best": record(best),
                      "candidates": [record(c) for c in candidates]}, indent=2))


if __name__ == "__main__":
    main()
