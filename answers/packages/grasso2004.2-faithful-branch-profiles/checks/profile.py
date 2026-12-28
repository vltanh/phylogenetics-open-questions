#!/usr/bin/env python3
"""Exact empirical-path POA profiles. Python standard library; rational arithmetic.

The graph's node identifiers, not residue labels, form the deterministic alphabet.
Input node IDs must be strings, with the empty string reserved for the source.
The finite mutation channel permits substitutions and deletions, not insertions.
"""
from __future__ import annotations

import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
from fractions import Fraction as F
import json
from pathlib import Path


@dataclass
class Trie:
    tag: str
    parent: "Trie | None"
    children: dict[str, "Trie"] = field(default_factory=dict)
    terminal: F = F(0)
    mass: F = F(0)
    state: int = -1


@dataclass(frozen=True)
class State:
    tag: str
    stop: F
    edges: tuple[tuple[str, F, int], ...]


class Profile:
    """Minimal deterministic refinement preserving original vertices and path law."""
    def __init__(self, records):
        self.weights = defaultdict(F)
        for path, weight in records:
            path, weight = tuple(path), F(weight)
            if weight < 0:
                raise ValueError("negative path weight")
            if any(not isinstance(v, str) or not v for v in path):
                raise ValueError("node IDs must be nonempty strings")
            if weight:
                self.weights[path] += weight
        self.total = sum(self.weights.values(), F(0))
        if not self.total:
            raise ValueError("positive total path weight required")
        self._check_dag()
        self.root = Trie("", None)
        self.nodes = [self.root]
        for path, weight in self.weights.items():
            node = self.root
            for tag in path:
                if tag not in node.children:
                    node.children[tag] = Trie(tag, node)
                    self.nodes.append(node.children[tag])
                node = node.children[tag]
            node.terminal += weight
        self.states = []
        signatures = {}
        for node in reversed(self.nodes):
            node.mass = node.terminal + sum((c.mass for c in node.children.values()), F(0))
            edges = tuple((label, child.mass / node.mass, child.state)
                          for label, child in sorted(node.children.items()))
            signature = State(node.tag, node.terminal / node.mass, edges)
            if signature not in signatures:
                signatures[signature] = len(self.states)
                self.states.append(signature)
            node.state = signatures[signature]
        self.start = self.root.state
        self.by_vertex = defaultdict(list)
        for node in self.nodes:
            self.by_vertex[node.tag].append(node)

    def _check_dag(self):
        adjacency = defaultdict(set)
        indegree = defaultdict(int)
        for path in self.weights:
            for v in path:
                indegree[v] += 0
            for a, b in zip(path, path[1:]):
                if b not in adjacency[a]:
                    adjacency[a].add(b)
                    indegree[b] += 1
        queue = deque(v for v in indegree if indegree[v] == 0)
        count = 0
        while queue:
            v = queue.popleft()
            count += 1
            for u in adjacency[v]:
                indegree[u] -= 1
                if indegree[u] == 0:
                    queue.append(u)
        if count != len(indegree):
            raise ValueError("the union of input paths is not a DAG")

    def probability(self, path):
        state, mass = self.start, F(1)
        for tag in path:
            edge = next((e for e in self.states[state].edges if e[0] == tag), None)
            if edge is None:
                return F(0)
            _, probability, state = edge
            mass *= probability
        return mass * self.states[state].stop

    def _distinguish(self, first, second):
        """Return an exact continuation cylinder whose two probabilities differ."""
        prefix, factor = [], F(1)
        while True:
            a, b = self.states[first], self.states[second]
            if a.stop != b.stop:
                return tuple(prefix), True, factor * a.stop, factor * b.stop
            ae = {label: (p, target) for label, p, target in a.edges}
            be = {label: (p, target) for label, p, target in b.edges}
            descend = None
            for label in sorted(ae.keys() | be.keys()):
                pa, sa = ae.get(label, (F(0), None))
                pb, sb = be.get(label, (F(0), None))
                if pa != pb:
                    return tuple(prefix + [label]), False, factor * pa, factor * pb
                if pa and sa != sb:
                    descend = label, pa, sa, sb
                    break
            if descend is None:
                raise AssertionError("distinct reachable states at the same vertex must differ")
            label, probability, first, second = descend
            prefix.append(label)
            factor *= probability

    @staticmethod
    def _prefix(node):
        path = []
        while node.parent is not None:
            path.append(node.tag)
            node = node.parent
        return tuple(reversed(path))

    def diagnostic(self):
        splits, witnesses = {}, []
        for vertex, nodes in sorted(self.by_vertex.items()):
            representatives = {}
            for node in nodes:
                representatives.setdefault(node.state, node)
            splits[vertex or "<source>"] = len(representatives)
            if len(representatives) > 1:
                a, b = list(representatives.values())[:2]
                suffix, exact, pa, pb = self._distinguish(a.state, b.state)
                witnesses.append({"vertex": vertex, "prefix_a": self._prefix(a),
                                  "prefix_b": self._prefix(b), "suffix": suffix,
                                  "event": "exact suffix" if exact else "suffix prefix",
                                  "conditional_a": str(pa), "conditional_b": str(pb)})
        return {"faithful_without_splitting": not witnesses,
                "trie_states": len(self.nodes), "minimal_states": len(self.states),
                "states_per_vertex": splits, "witnesses": witnesses}

    def query_probability(self, query, emission, deletion=F(0)):
        """Sum over all reference paths and deletion/substitution histories.

        emission[tag][letter] is a nonnegative rational distribution with total 1.
        deletion is a probability shared by all source positions.
        """
        deletion = F(deletion)
        if not 0 <= deletion <= 1:
            raise ValueError("deletion probability must be in [0,1]")
        tags = {v for path in self.weights for v in path}
        for tag in tags:
            if tag not in emission:
                raise ValueError("missing emission profile: " + tag)
            if any(F(p) < 0 for p in emission[tag].values()):
                raise ValueError("negative emission probability")
            if sum(map(F, emission[tag].values()), F(0)) != 1:
                raise ValueError("each emission profile must sum to 1")
        values = []
        for state in self.states:
            row = [F(0)] * (len(query) + 1)
            row[-1] = state.stop
            for tag, probability, child in state.edges:
                assert child < len(values)
                for j in range(len(query) + 1):
                    conditional = deletion * values[child][j]
                    if j < len(query):
                        conditional += ((1 - deletion) * F(emission[tag].get(query[j], 0))
                                        * values[child][j + 1])
                    row[j] += probability * conditional
            values.append(row)
        return values[self.start][0]

    def local_graph(self):
        """The edge-marginal model to which the diagnostic is compared."""
        visits, stops = defaultdict(F), defaultdict(F)
        edges = defaultdict(lambda: defaultdict(F))
        for path, weight in self.weights.items():
            full = ("",) + path
            for vertex in full:
                visits[vertex] += weight
            stops[full[-1]] += weight
            for a, b in zip(full, full[1:]):
                edges[a][b] += weight
        return {v: {"stop": stops[v] / visits[v],
                    "edges": {u: w / visits[v] for u, w in edges[v].items()}}
                for v in visits}


def local_probability(graph, path):
    vertex, mass = "", F(1)
    for u in path:
        if u not in graph[vertex]["edges"]:
            return F(0)
        mass *= graph[vertex]["edges"][u]
        vertex = u
    return mass * graph[vertex]["stop"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    profile = Profile((r["path"], r["weight"]) for r in data["paths"])
    report = profile.diagnostic()
    if "query" in data:
        likelihood = profile.query_probability(data["query"], data["emission"],
                                               F(data.get("deletion", "0")))
        report["query_probability"] = str(likelihood)
        if "null_probability" in data:
            null = F(data["null_probability"])
            if null <= 0:
                raise ValueError("positive query null probability required")
            report["likelihood_ratio"] = str(likelihood / null)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
