#!/usr/bin/env python3
"""Compute Farris indices conditional on resolved pairwise tree-edge alignments."""

import argparse
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path


class DisjointSet:
    def __init__(self, items):
        self.parent = {item: item for item in items}
        self.size = dict.fromkeys(self.parent, 1)

    def find(self, item):
        while self.parent[item] != item:
            self.parent[item] = self.parent[self.parent[item]]
            item = self.parent[item]
        return item

    def merge(self, a, b):
        a, b = self.find(a), self.find(b)
        if a == b:
            return
        if self.size[a] < self.size[b]:
            a, b = b, a
        self.parent[b] = a
        self.size[a] += self.size[b]


def cost_table(alphabet, values=None):
    if len(set(alphabet)) != len(alphabet) or "-" not in alphabet:
        raise ValueError("alphabet must contain distinct symbols including '-'")
    if values is None:
        return {(a, b): int(a != b) for a in alphabet for b in alphabet}
    if len(values) != len(alphabet) or any(len(row) != len(alphabet) for row in values):
        raise ValueError("cost matrix shape must match the alphabet")
    costs = {(a, b): Fraction(values[i][j])
             for i, a in enumerate(alphabet) for j, b in enumerate(alphabet)}
    for a in alphabet:
        if costs[a, a] != 0:
            raise ValueError("self-transition costs must be zero")
        for b in alphabet:
            if a != b and (costs[a, b] <= 0 or costs[a, b] != costs[b, a]):
                raise ValueError("unequal-state costs must be positive and symmetric")
            if any(costs[a, b] > costs[a, c] + costs[c, b] for c in alphabet):
                raise ValueError("the cost matrix must satisfy the triangle inequality")
    return costs


def traverse_tree(vertices, alignments):
    neighbors = {v: set() for v in vertices}
    for u, v, *_ in alignments:
        if u not in neighbors or v not in neighbors or u == v or v in neighbors[u]:
            raise ValueError("each edge must occur once and join distinct known vertices")
        neighbors[u].add(v)
        neighbors[v].add(u)
    leaves = tuple(sorted(v for v in vertices if len(neighbors[v]) == 1))
    if len(leaves) < 3 or len(alignments) != len(vertices) - 1:
        raise ValueError("expected a tree with at least three leaves")
    root = next(v for v in vertices if len(neighbors[v]) > 1)
    order = [root]
    visited = {root}
    children = {v: [] for v in vertices}
    for v in order:
        for w in sorted(neighbors[v] - visited):
            children[v].append(w)
            order.append(w)
            visited.add(w)
    if len(order) != len(vertices):
        raise ValueError("tree must be connected")
    return leaves, order, children


def trace_components(words, alignments, costs):
    positions = ((v, i) for v, word in words.items() for i in range(len(word)))
    components = DisjointSet(positions)
    replay = 0
    for u, v, a, b in alignments:
        if len(a) != len(b) or a.replace("-", "") != words[u] or b.replace("-", "") != words[v]:
            raise ValueError("aligned rows must have equal length and encode the two vertex words")
        i = j = 0
        for left, right in zip(a, b):
            if left != "-" and right != "-":
                components.merge((u, i), (v, j))
            elif left == right == "-":
                raise ValueError("each input edge alignment must omit double gaps")
            i += left != "-"
            j += right != "-"
            replay += costs[left, right]
    columns = {}
    for v, i in components.parent:
        col = columns.setdefault(components.find((v, i)), {})
        if v in col:
            raise ValueError("a trace includes two positions of the same vertex")
        col[v] = words[v][i]
    return tuple(columns.values()), replay


def parsimony(tip_map, order, children, costs, alphabet):
    scalars = {}
    for v in reversed(order):
        if v in tip_map:
            scalars[v] = {tip_map[v]: 0}
            continue
        scalars[v] = {
            a: sum(min(costs[a, b] + s for b, s in scalars[w].items()) for w in children[v])
            for a in alphabet
        }
    return min(scalars[order[0]].values())


def mst_cost(states, costs):
    first, *other = states
    frontier = {a: costs[first, a] for a in other}
    total = 0
    while frontier:
        closest = min(frontier, key=frontier.__getitem__)
        total += frontier.pop(closest)
        for a in frontier:
            frontier[a] = min(frontier[a], costs[closest, a])
    return total


def minimum_cost(tip_states, costs, alphabet):
    observed = tuple(sorted(set(tip_states)))
    unobserved = [a for a in alphabet if a not in observed]
    return min(mst_cost(observed + subset, costs)
               for n in range(len(unobserved) + 1)
               for subset in combinations(unobserved, n))


def maximum_cost(tip_states, costs, alphabet):
    return min(sum(costs[a, b] for b in tip_states) for a in alphabet)


def conditional_indices(words, alignments, alphabet="ACGT-", values=None):
    if any(any(a == "-" or a not in alphabet for a in word) for word in words.values()):
        raise ValueError("vertex words must be ungapped strings over the named alphabet")
    costs = cost_table(alphabet, values)
    leaves, order, children = traverse_tree(words, alignments)
    columns, replay = trace_components(words, alignments, costs)
    retained = 0
    cache = {}
    m_total = s_total = g_total = 0
    for col in columns:
        tips = tuple(col.get(v, "-") for v in leaves)
        if all(a == "-" for a in tips):
            continue
        retained += 1
        if tips not in cache:
            cache[tips] = (
                minimum_cost(tips, costs, alphabet),
                parsimony(dict(zip(leaves, tips)), order, children, costs, alphabet),
                maximum_cost(tips, costs, alphabet),
            )
        m, s, g = cache[tips]
        m_total += m
        s_total += s
        g_total += g
    ci = Fraction(m_total, s_total) if s_total else Fraction(1)
    ri = Fraction(g_total - s_total, g_total - m_total) if g_total != m_total else Fraction(1)
    return {
        "minimum": m_total, "conditional_cost": s_total, "maximum": g_total,
        "trace_cost": replay, "trace_excess": replay - s_total,
        "ci": ci, "ri": ri, "retained_components": retained,
        "discarded_components": len(columns) - retained,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("history", type=Path)
    path = parser.parse_args().history
    raw = json.loads(path.read_text(), parse_float=Fraction)
    result = conditional_indices(raw["words"], raw["alignments"],
                                 raw.get("alphabet", "ACGT-"), raw.get("cost_matrix"))
    print(json.dumps(result, default=str, indent=2))


if __name__ == "__main__":
    main()
