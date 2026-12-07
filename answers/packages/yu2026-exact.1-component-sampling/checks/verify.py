#!/usr/bin/env python3
"""Check exact weighted counting, orbit correction and assembled network validity."""

from collections import Counter
from functools import cache
from itertools import product
from math import comb, factorial, prod
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "src"))
from component_sampling import (ComponentSampler, ComponentTree, allowed_series,
                                power_values, stabilizer_size, template_stabilizer, templates)


@cache
def all_trees(leaves):
    if len(leaves) == 1:
        return [ComponentTree([(0, 1)], {1: leaves[0]})]
    trees = []
    for tree in all_trees(leaves[:-1]):
        branch = 2 * len(leaves) - 2
        leaf = branch + 1
        for i, (parent, child) in enumerate(tree.arcs):
            arcs = tree.arcs[:]
            arcs[i] = (parent, branch)
            arcs.extend(((branch, child), (branch, leaf)))
            trees.append(ComponentTree(arcs, {**tree.leaves, leaf: leaves[-1]}))
    return trees


def decorations(n, r):
    """Directly enumerate every slotted tuple for the small comparison tiers."""
    for template in templates(r):
        for location in product(range(r + 1), repeat=n):
            choices = []
            for i, (ports, pairs) in enumerate(zip(template.ports, template.forbidden)):
                tips = tuple(j for j, component in enumerate(location, 1) if component == i)
                local = []
                if tips or ports:
                    for tree in all_trees(tips + ports):
                        parent = {tree.leaves[v]: u for u, v in tree.arcs if v in tree.leaves}
                        if all(parent[a] != parent[b] for a, b in pairs):
                            local.append(tree)
                choices.append(local)
            for decorated in product(*choices):
                yield template, decorated


def verify_edges(network, n, r):
    u_in = Counter(b for _, b in network.arcs)
    u_out = Counter(a for a, _ in network.arcs)
    nodes = set(u_out) | set(u_in)
    taxa = dict(network.taxa)
    assert len(network.arcs) == len(set(network.arcs)) == 2 * n + 3 * r - 1
    assert set(taxa.values()) == set(range(1, n + 1))
    assert sum(u_in[u] == 2 for u in nodes) == r
    assert (u_in[network.root], u_out[network.root]) == (0, 1)
    for u in nodes - {network.root}:
        expected = {(1, 0)} if u in taxa else {(1, 2), (2, 1)}
        assert (u_in[u], u_out[u]) in expected
    reached = {network.root}
    predecessors = {v: {u for u, w in network.arcs if w == v} for v in nodes}
    while True:
        extra = {v for v in nodes if v not in reached and predecessors[v] <= reached}
        if not extra:
            break
        reached.update(extra)
    assert reached == nodes


def check_local_counts():
    for real_tips in range(13):
        for ports in range(9):
            for f in range(ports // 2 + 1):
                total = real_tips + ports
                collapsed = sum(
                    (-1)**i * comb(f, i) * (prod(range(1, 2 * (total - i) - 2, 2))
                                            if total - i > 0 else 0)
                    for i in range(f + 1)
                )
                coefficient = sum(value * power_values(exponent, real_tips)[real_tips]
                                  for exponent, value in allowed_series(ports, f).items())
                assert coefficient == collapsed
                if collapsed:
                    assert 3 * collapsed >= 2 * prod(range(1, 2 * total - 2, 2))


def check_enumeration():
    # Yu et al. (2026), Table 1, includes the empty one-taxon one-reticulation tier.
    expected_sizes = {(4, 0): 15, (1, 1): 0, (4, 1): 228,
                      (1, 2): 1, (2, 2): 18, (3, 2): 279, (1, 3): 9, (2, 3): 225}
    observed_symmetry_orders = set()
    for (n, r), expected in expected_sizes.items():
        count = 0
        symmetries = 0
        groups = {}
        for template, decorated in decorations(n, r):
            if template not in groups:
                groups[template] = template_stabilizer(template)
            group = groups[template]
            count += 1
            correction = stabilizer_size(decorated)
            assert correction == stabilizer_size(decorated, group)
            assert correction <= len(group) & -len(group)
            observed_symmetry_orders.add(correction)
            symmetries += correction
        assert symmetries == expected * factorial(r) * 2**r
        if expected:
            sampler = ComponentSampler(n, r)
            assert sampler.total == count
            verify_edges(sampler.draw(Random(9000 + n + r)), n, r)
        else:
            assert not count
            try:
                ComponentSampler(n, r)
            except ValueError as error:
                assert str(error) == "the chosen tier is empty"
            else:
                raise AssertionError("empty tier accepted")
    assert {1, 2} <= observed_symmetry_orders


def check_larger_draws():
    rng = Random(2101068)
    sampler = ComponentSampler(120, 3)
    for _ in range(8):
        verify_edges(sampler.draw(rng), sampler.n, sampler.r)


if __name__ == "__main__":
    check_local_counts()
    check_enumeration()
    check_larger_draws()
    print("PASS: Laurent counts, exhaustive decorations and orbit corrections in eight tiers, and valid larger draws")
