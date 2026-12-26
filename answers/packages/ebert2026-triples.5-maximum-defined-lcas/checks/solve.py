"""Exact maximum well-defined LCA solver for source rooted or anchored triples."""

import argparse
from dataclasses import dataclass
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def pair(x, y):
    return frozenset((x, y))


def support(triple, anchored):
    x, y, z = triple
    result = (pair(x, y), pair(x, z))
    if anchored:
        return result
    return result + (pair(y, z),)


@dataclass(frozen=True)
class Instance:
    leaves: tuple
    required: tuple
    forbidden: tuple
    anchored: bool = False

    def __post_init__(self):
        if not self.leaves or len(self.leaves) != len(set(self.leaves)):
            raise ValueError("The leaf labels must be distinct and nonempty")
        universe = set(self.leaves)
        for triple in self.required + self.forbidden:
            if len(triple) != 3 or len(set(triple)) != 3 or not set(triple) <= universe:
                raise ValueError("A triple must have three distinct listed leaves")

    @property
    def pairs(self):
        return tuple(pair(x, y) for x, y in combinations(self.leaves, 2))

    @property
    def optional(self):
        required = {p for triple in self.required for p in support(triple, self.anchored)}
        forbidden = {p for triple in self.forbidden for p in support(triple, self.anchored)}
        return frozenset(forbidden - required)


@dataclass
class Network:
    children: list
    leaves: dict

    def add(self, children):
        index = len(self.children)
        self.children.append(set(children))
        return index


def close(instance, known_pairs):
    """Return the least feasible descendant preorder on active pair symbols."""
    active = tuple(pair(x, x) for x in instance.leaves) + tuple(
        p for p in instance.pairs if p in known_pairs
    )
    index = {p: i for i, p in enumerate(active)}
    size = len(active)
    descendants = [1 << v for v in range(size)]

    def imply(lower, upper):
        before = descendants[upper]
        descendants[upper] |= 1 << lower
        return descendants[upper] != before

    endpoints = []
    for j in range(len(instance.leaves), size):
        x, y = active[j]
        xi, yi = index[pair(x, x)], index[pair(y, y)]
        endpoints.append((j, (1 << xi) | (1 << yi)))
        imply(xi, j)
        imply(yi, j)

    required = []
    for triple in instance.required:
        lower, upper, *second = (index[p] for p in support(triple, instance.anchored))
        imply(lower, upper)
        if second:
            imply(upper, second[0])
            imply(second[0], upper)
        required.append((lower, upper))

    forbidden = []
    for triple in instance.forbidden:
        pairs = support(triple, instance.anchored)
        if all(p in index for p in pairs):
            forbidden.append(tuple(index[p] for p in pairs))

    while True:
        # Warshall's algorithm with one bit set for each known descendant.
        for mid in range(size):
            bit = 1 << mid
            for upper, row in enumerate(descendants):
                if row & bit:
                    descendants[upper] |= descendants[mid]

        if any(descendants[i] != 1 << i for i in range(len(instance.leaves))):
            return None
        if any(descendants[lower] & (1 << upper) for lower, upper in required):
            return None

        changed = False
        for upper, row in enumerate(descendants):
            for lower, mask in endpoints:
                if row & mask == mask:
                    changed |= imply(lower, upper)
        for lower, upper, *second in forbidden:
            if not descendants[upper] & (1 << lower):
                continue
            if second:
                sibling, = second
                if not (descendants[upper] & (1 << sibling)
                        and descendants[sibling] & (1 << upper)):
                    continue
            changed |= imply(upper, lower)
        if not changed:
            return active, tuple(descendants)


def quotient_network(instance, closure, missing):
    """Materialize the quotient preorder and add two private parents per omitted pair."""
    active, rows = closure
    network = Network([], {})
    cls = {}
    rep = {}
    for v, below in enumerate(rows):
        equivalent = next((p for p in rep if below & (1 << p) and rows[p] & (1 << v)), None)
        if equivalent is None:
            rep[v] = network.add(())
            cls[v] = rep[v]
        else:
            cls[v] = rep[equivalent]

    for v, p in enumerate(active[:len(instance.leaves)]):
        x, = p
        network.leaves[x] = cls[v]
    # All strict quotient comparisons suffice, including transitive arcs.
    for p, parent in rep.items():
        network.children[parent].update(
            child for q, child in rep.items() if q != p and rows[p] & (1 << q)
        )
    add_ambiguous_pairs(network, (p for p in instance.pairs if p in missing))
    return network


def add_ambiguous_pairs(network, missing):
    for p in missing:
        endpoint_ids = [network.leaves[x] for x in p]
        network.add(endpoint_ids)
        network.add(endpoint_ids)
    nonroots = set().union(*network.children)
    roots = set(range(len(network.children))) - nonroots
    if len(roots) > 1:
        network.add(roots)


def solve(instance):
    """Minimize omitted pairs by branching on inclusion-minimal conflicts."""
    optional = instance.optional
    mandatory = frozenset(instance.pairs) - optional

    @cache
    def feasibility(retained):
        return close(instance, mandatory | retained)

    if feasibility(frozenset()) is None:
        return None

    def conflict(retained):
        core = retained
        for p in instance.pairs:
            if p in core and feasibility(core - {p}) is None:
                core = core - {p}
        return core

    @cache
    def search(retained, budget):
        if feasibility(retained) is not None:
            return retained
        if budget == 0:
            return None
        core = conflict_cache(retained)
        for p in instance.pairs:
            if p not in core:
                continue
            answer = search(retained - {p}, budget - 1)
            if answer is not None:
                return answer
        return None

    conflict_cache = cache(conflict)
    for budget in range(len(optional) + 1):
        retained = search(optional, budget)
        if retained is not None:
            missing = optional - retained
            return missing, quotient_network(instance, feasibility(retained), missing)
    raise AssertionError("The mandatory set was feasible")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    args = parser.parse_args()
    data = json.loads(args.instance.read_text())
    instance = Instance(
        tuple(data["leaves"]),
        tuple(map(tuple, data["required"])),
        tuple(map(tuple, data["forbidden"])),
        data.get("anchored", False),
    )
    result = solve(instance)
    if result is None:
        print(json.dumps({"feasible": False}))
        return
    missing, network = result
    print(json.dumps({
        "feasible": True,
        "well_defined_count": len(instance.pairs) - len(missing),
        "ambiguous_pairs": sorted(sorted(p) for p in missing),
        "leaves": network.leaves,
        "edges": [[v, child] for v, row in enumerate(network.children) for child in sorted(row)],
    }, indent=2))


if __name__ == "__main__":
    main()
