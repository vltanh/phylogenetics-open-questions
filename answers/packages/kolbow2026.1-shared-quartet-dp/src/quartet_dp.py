"""Shared four-lineage dynamic programming on a fixed binary-parent network.

Input nodes are in parent-before-child order; node 0 is the unique root.
Each parent arc has its no-pair-coalescence probability z=exp(-t).
Fractions give exact evaluation when z and inheritance weights are rational.
No graph copy or induced-subnetwork construction is performed.
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import argparse
import json
import math


@dataclass(frozen=True)
class Node:
    parents: tuple[int, ...]
    survival: tuple[Fraction, ...] = ()
    gamma: Fraction = Fraction(1)
    rho: Fraction = Fraction(0)


def split_index(i: int, j: int) -> int:
    """0:01|23, 1:02|13, 2:03|12."""
    a, b = sorted((i, j))
    return {(0, 1): 0, (2, 3): 0,
            (0, 2): 1, (1, 3): 1,
            (0, 3): 2, (1, 2): 2}[a, b]


class SharedQuartetDP:
    def __init__(self, nodes: list[Node], *, canonical: bool = True):
        self.nodes = tuple(nodes)
        self.canonical = canonical
        if not self.nodes or self.nodes[0].parents:
            raise ValueError("node 0 must be the root")
        for v, node in enumerate(self.nodes):
            if v and len(node.parents) not in (1, 2):
                raise ValueError("every nonroot node needs one or two parents")
            if len(node.parents) != len(node.survival):
                raise ValueError("one survival probability is required per parent arc")
            if any(p < 0 or p >= v for p in node.parents):
                raise ValueError("parents must have strictly smaller indices")
            if any(z < 0 or z > 1 for z in node.survival):
                raise ValueError("survival probabilities must lie in [0,1]")
            if not 0 <= node.gamma <= 1:
                raise ValueError("inheritance probability must lie in [0,1]")
            if not 0 <= node.rho <= 1:
                raise ValueError("inheritance correlation must lie in [0,1]")
        self.transitions = 0
        self._cached = lru_cache(maxsize=None)(self._evaluate)

    def cf(self, state: tuple[int, int, int, int]):
        if len(state) != 4 or any(v < 0 or v >= len(self.nodes) for v in state):
            raise ValueError("a state consists of four existing node indices")
        if not self.canonical:
            return self._cached(state)
        # A label permutation only permutes the three output coordinates.
        order = sorted(range(4), key=lambda i: (state[i], i))
        key = tuple(state[i] for i in order)
        result = self._cached(key)
        out = [Fraction(0)] * 3
        for k, pair in enumerate(((0, 1), (0, 2), (0, 3))):
            out[split_index(order[pair[0]], order[pair[1]])] = result[k]
        return tuple(out)

    def _evaluate(self, state):
        if any(state.count(v) >= 3 for v in set(state)):
            return (Fraction(1, 3),) * 3
        v = max(state)
        labels = [i for i in range(4) if state[i] == v]
        node = self.nodes[v]
        if not node.parents:
            raise AssertionError("a nonterminal maximum cannot be the root")
        out = [Fraction(0)] * 3

        def add(weight, target):
            self.transitions += 1
            continuation = self.cf(tuple(target))
            for k in range(3):
                out[k] += weight * continuation[k]

        if len(labels) == 1:
            i = labels[0]
            probabilities = (Fraction(1),) if len(node.parents) == 1 else (node.gamma, 1-node.gamma)
            for p, weight in zip(node.parents, probabilities):
                target = list(state)
                target[i] = p
                add(weight, target)
        else:
            i, j = labels
            split = split_index(i, j)
            if len(node.parents) == 1:
                p, z = node.parents[0], node.survival[0]
                target = list(state)
                target[i] = target[j] = p
                out[split] += 1-z
                add(z, target)
            else:
                g = node.gamma
                r = node.rho
                same0 = g*g+r*g*(1-g)
                same1 = (1-g)*(1-g)+r*g*(1-g)
                different = (1-r)*g*(1-g)
                for p, z, weight in zip(node.parents, node.survival, (same0, same1)):
                    target = list(state)
                    target[i] = target[j] = p
                    out[split] += weight * (1-z)
                    add(weight*z, target)
                for a, b in ((0, 1), (1, 0)):
                    target = list(state)
                    target[i], target[j] = node.parents[a], node.parents[b]
                    add(different, target)
        return tuple(out)

    def all_quartets(self, leaves=None):
        if leaves is None:
            parent_nodes = {p for node in self.nodes for p in node.parents}
            leaves = [v for v in range(len(self.nodes)) if v not in parent_nodes]
        return {q: self.cf(q) for q in combinations(sorted(leaves), 4)}

    @property
    def states(self):
        return self._cached.cache_info().currsize


def load_network(data):
    return [Node(tuple(x["parents"]), tuple(Fraction(str(z)) for z in x.get("survival", [])),
                 Fraction(str(x.get("gamma", 1))), Fraction(str(x.get("rho", 0)))) for x in data["nodes"]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("network", help="JSON network with parent-first nodes")
    args = parser.parse_args()
    with open(args.network) as f:
        data = json.load(f)
    dp = SharedQuartetDP(load_network(data))
    values = dp.all_quartets(data.get("leaves"))
    print(json.dumps({"quartets": {",".join(map(str, q)): [str(x) for x in p] for q, p in values.items()},
                      "memoized_states": dp.states, "continuation_terms": dp.transitions}, indent=2))


if __name__ == "__main__":
    main()
