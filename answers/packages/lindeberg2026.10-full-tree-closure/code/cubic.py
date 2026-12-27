"""Reduce cubic vertex cover to the minimum-generator problem for a full LCA order."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import json

from relations import profile, relation, represents


@dataclass(frozen=True)
class Circuit:
    """Node v has ports 2v and 2v+1. The extra pair follows all node pairs."""

    parents: tuple[tuple[int, int], ...]

    def __post_init__(self):
        if not self.parents or any(len(row) != 2 or len(set(row)) != 2 or v in row
                                   for v, row in enumerate(self.parents)):
            raise ValueError("every node needs distinct, nonself parents")
        if {u for row in self.parents for u in row} != set(self.nodes):
            raise ValueError("each parent must be a node and each node must have an output")

    @property
    def nodes(self):
        return range(len(self.parents))

    @property
    def leaves(self):
        return range(2 * len(self.parents) + 2)

    @staticmethod
    def pair(v):
        return (2 * v, 2 * v + 1)

    @property
    def top(self):
        return self.pair(len(self.parents))

    def mandatory(self):
        return {((2 * v + b,), self.pair(u))
                for v, row in enumerate(self.parents) for b, u in enumerate(row)}

    def order(self):
        masks = {(x,): {x} for x in self.leaves}
        masks.update({self.pair(v): set(self.pair(v)) for v in self.nodes})
        for (x,), q in self.mandatory():
            masks[q].add(x)
        masks[self.top] = set(self.leaves)
        return relation(masks)

    def arcs(self, seeds):
        seeds = set(seeds)
        if not seeds <= set(self.nodes):
            raise ValueError("unknown seed node")
        return self.mandatory() | {(self.pair(v), self.top) for v in seeds}

    def hits(self, seeds):
        """Delete seeds and nodes whose parents have both disappeared."""
        remaining = set(self.nodes) - set(seeds)
        while remaining:
            ready = {v for v in remaining if remaining.isdisjoint(self.parents[v])}
            if not ready:
                return False
            remaining.difference_update(ready)
        return True

    def extract(self, arcs):
        """Take the tags of all nonmarker sources in the top column."""
        return {p[0] // 2 for p, q in arcs if q == self.top and p[0] not in self.top}


def split(adjacency):
    """The main and auxiliary nodes of vertex v are numbered 2v and 2v+1."""
    if not adjacency:
        raise ValueError("expected a nonempty graph")
    parents = []
    for v, row in enumerate(adjacency):
        if len(row) != 3 or len(set(row)) != 3 or v in row:
            raise ValueError("expected a simple cubic graph")
        if any(type(u) is not int or u not in range(len(adjacency))
               or v not in adjacency[u] for u in row):
            raise ValueError("adjacency lists must be symmetric on the given vertex set")
        a, b, c = row
        parents.extend([(2 * a, 2 * v + 1), (2 * b, 2 * c)])
    return Circuit(tuple(parents))


def covers(adjacency, cover):
    return all(type(v) is int and v in range(len(adjacency)) for v in cover) and all(
        v in cover or u in cover for v, row in enumerate(adjacency) for u in row)


def encode(adjacency, cover):
    circuit = split(adjacency)
    if not covers(adjacency, cover):
        raise ValueError("invalid vertex cover")
    return circuit.arcs({2 * v for v in cover})


def decode(adjacency, arcs):
    circuit = split(adjacency)
    if not represents(circuit.leaves, circuit.order(), arcs):
        raise ValueError("invalid generator")
    return {u // 2 for u in circuit.extract(arcs)}


def greedy_complement(adj):
    """Skip the neighbours of each retained vertex in the given iteration order."""
    allowed = set(range(len(adj)))
    skipped = set()
    for v, row in enumerate(adj):
        if v in allowed:
            allowed.remove(v)
            for u in row:
                if u in allowed:
                    allowed.remove(u)
                    skipped.add(u)
    return skipped


def approximate(leaves, order):
    """Recognize a circuit order up to relabelling and give a 4/3 generator."""
    leaves = frozenset(leaves)
    masks = profile(leaves, order)
    pairs = sorted(p for p in masks if len(p) == 2)
    if len(pairs) * 2 != len(leaves) or {x for p in pairs for x in p} != leaves:
        raise ValueError("supported pairs must partition the leaves")
    tops = [p for p in pairs if masks[p] == leaves]
    if len(tops) != 1:
        raise ValueError("a circuit order needs a unique top pair")
    top, = tops
    pairs.remove(top)
    ports = {}
    for v, p in enumerate(pairs):
        for x in masks[p] - set(p):
            if x in ports or x in top:
                raise ValueError("unexpected port in a lower span")
            ports[x] = v
    if set(ports) != leaves - set(top):
        raise ValueError("incomplete list of port hits")
    circuit = Circuit(tuple(tuple(ports[x] for x in p) for p in pairs))
    names = [x for p in pairs + [top] for x in p]

    def translate(arcs):
        return {(tuple(names[i] for i in p), tuple(names[j] for j in q)) for p, q in arcs}

    if translate(circuit.order()) != order:
        raise ValueError("circuit reconstruction failed")
    seeds = greedy_complement(circuit.parents)
    return translate(circuit.arcs(seeds))


def approximate_cubic(adjacency):
    """Produce a 19/18 generator when a cubic graph presentation is available."""
    split(adjacency)
    return encode(adjacency, greedy_complement(adjacency))


def instance(data):
    adjacency = data["adjacency"]
    circuit = split(adjacency)
    k = data["k"]
    if type(k) is not int or k < 0:
        raise ValueError("the decision threshold must be a nonnegative integer")
    result = {"leaves": list(circuit.leaves), "full_order": sorted(circuit.order()),
              "threshold": 4 * len(adjacency) + k}
    if data.get("approximate", False):
        result["circuit_approximation"] = sorted(approximate(circuit.leaves, circuit.order()))
        result["cubic_approximation"] = sorted(approximate_cubic(adjacency))
    if "cover" in data:
        cover = set(data["cover"])
        if len(cover) > k:
            raise ValueError("the cover exceeds the decision threshold")
        arcs = encode(adjacency, cover)
        result["comparisons"] = sorted(arcs)
        result["decoded_cover"] = sorted(decode(adjacency, arcs))
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    args = parser.parse_args()
    print(json.dumps(instance(json.loads(args.instance.read_text())), indent=2))
