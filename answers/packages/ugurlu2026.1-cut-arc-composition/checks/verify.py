"""Synthetic tests against independent global parent-choice enumeration."""

from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "code"))
from soft_containment import ComponentTree, Network, directed_bridges, local_target, solve


def walk_clusters(network, incoming):
    """Compute cluster labels by tracing globally selected root paths."""
    descendant = {v: set() for v in network.order}
    for leaf, label in network.labels.items():
        v = leaf
        while v != network.root:
            descendant[v].add(label)
            if v in incoming:
                v = incoming[v]
            else:
                v, = network.parents[v]
        descendant[v].add(label)
    return {frozenset(labels) for labels in descendant.values() if labels}


def global_clusters(network):
    return [
        walk_clusters(network, dict(zip(network.reticulations, picked)))
        for picked in product(*(network.parents[v] for v in network.reticulations))
    ]


def slow_bridges(network):
    answer = set()
    for a, b in network.arcs:
        seen = {a}
        stack = [a]
        while stack:
            v = stack.pop()
            for u in network.undirected[v]:
                if {u, v} == {a, b}:
                    continue
                if u not in seen:
                    seen.add(u)
                    stack.append(u)
        if b not in seen:
            answer.add((a, b))
    return answer


def large_tree_child(d=3):
    # Stem, branching root, d parents with private leaf children, and one shared reticulation.
    arcs = [(0, 1)]
    label = {}
    retic = 2 * d + 2
    for i in range(d):
        parent = i + 2
        leaf = d + 2 + i
        arcs.extend([(1, parent), (parent, leaf), (parent, retic)])
        label[leaf] = i
    label[retic + 1] = d
    return Network(0, tuple([*arcs, (retic, retic + 1)]), label)


def visible():
    # Two parents have only reticulation children, and both reticulations are visible.
    return Network(
        0, ((0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 6), (5, 7)),
        {6: 0, 7: 1},
    )


def invisible():
    # Reticulation 6 is avoidable on all leaf paths, but 7 is not.
    return Network(
        0, ((0, 1), (1, 2), (1, 3), (2, 4), (2, 6), (3, 5), (3, 8), (8, 6),
            (8, 7), (6, 7), (7, 9)),
        {4: 0, 5: 1, 9: 2},
    )


def attach(top, taxon, bottom):
    leaf, = (v for v, label in top.labels.items() if label == taxon)
    tail, = top.parents[leaf]
    entry, = bottom.outgoing[bottom.root]
    offset = 1 + max(top.order)
    label_offset = 1 + max(top.labels.values())
    arcs = [(a, b) for a, b in top.arcs if b != leaf]
    arcs.append((tail, offset + entry))
    arcs.extend((a + offset, b + offset) for a, b in bottom.arcs if a != bottom.root)
    labels = {v: x for v, x in top.labels.items() if v != leaf}
    labels.update({v + offset: x + label_offset for v, x in bottom.labels.items()})
    return Network(top.root, tuple(arcs), labels)


def random_tree(taxa, rng):
    clusters = []
    components = [frozenset([taxon]) for taxon in taxa]
    while len(components) >= 2:
        chosen = rng.sample(components, rng.randint(2, min(4, len(components))))
        components = [c for c in components if c not in chosen]
        clade = frozenset().union(*chosen)
        components.append(clade)
        clusters.append(clade)
    return set(clusters)


def generated(n, reticulations, rng):
    arcs = [(0, 1), *[(1, j + 2) for j in range(n)]]
    leaves = {j + 2: j for j in range(n)}
    network = Network(0, tuple(arcs), leaves)
    for _ in range(reticulations):
        first, second = n + 2 + _ * 2, n + 3 + _ * 2
        for _attempt in range(100):
            a, b = rng.sample(list(network.arcs), 2)
            replacement = [e for e in network.arcs if e not in (a, b)]
            replacement.extend([
                (a[0], first), (first, a[1]), (b[0], second), (second, b[1]), (first, second),
            ])
            try:
                network = Network(0, tuple(replacement), leaves)
            except ValueError:
                continue
            break
    return network


@lru_cache
def all_rooted(taxa):
    if len(taxa) == 1:
        return (frozenset([frozenset(taxa)]),)
    # Build partitions via successively inserting the next taxon into a block or a new block.
    partitions = [()]
    for x in taxa:
        new = []
        for blocks in partitions:
            new.append((*blocks, (x,)))
            for j in range(len(blocks)):
                new.append((*blocks[:j], (*blocks[j], x), *blocks[j + 1:]))
        partitions = new
    family = []
    for blocks in partitions:
        if len(blocks) >= 2:
            for children in product(*(all_rooted(block) for block in blocks)):
                family.append(frozenset().union(*children, [frozenset(taxa)]))
    return tuple(family)


def main():
    rng = random.Random(20261204)
    tc, rv, nv = large_tree_child(), visible(), invisible()
    assert tc.is_tree_child() and any(len(tc.parents[v]) == 3 for v in tc.reticulations)
    assert not rv.is_tree_child() and rv.is_binary_visible()
    assert not nv.is_visible() and len(nv.reticulations) == 2
    hybrid = attach(tc, 3, rv)
    assert not hybrid.is_tree_child() and not hybrid.is_binary_visible()
    branch = attach(hybrid, 5, nv)
    assert not branch.is_visible()
    assert all(
        p.is_tree_child() or p.is_binary_visible() or len(p.reticulations) <= 2
        for p in ComponentTree(branch).networks
    )
    named = [tc, rv, nv, hybrid, branch, attach(rv, 0, tc), large_tree_child(7)]
    results = {
        "networks": 0, "bridge_comparisons": 0, "target_comparisons": 0,
        "positive_witnesses_replayed": 0, "crossing_cluster_rejections": 0,
        "local_targets_reconstructed": 0, "global_switchings_enumerated": 0,
        "all_hierarchies_cases": 0,
    }
    networks = named + [generated(n, r, rng) for n in range(2, 8) for r in range(6)]
    networks += [attach(generated(3, 3, rng), 0, generated(4, 3, rng)) for _ in range(18)]
    for network in networks:
        assert directed_bridges(network) == slow_bridges(network)
        results["bridge_comparisons"] += len(network.arcs)
        results["networks"] += 1
        actual = global_clusters(network)
        results["global_switchings_enumerated"] += len(actual)
        labels = tuple(sorted(network.labels.values()))
        if len(labels) <= 5:
            targets = all_rooted(labels)
            results["all_hierarchies_cases"] += len(targets)
        else:
            targets = [random_tree(labels, rng) for _ in range(130)]
        targets = [*targets, *actual]
        decomposition = ComponentTree(network)
        for requirements in targets:
            witness = solve(network, requirements)
            assert (witness is not None) == any(requirements <= real for real in actual)
            results["target_comparisons"] += 1
            if witness is not None:
                assert set(witness) == set(network.reticulations)
                assert requirements <= walk_clusters(network, witness)
                results["positive_witnesses_replayed"] += 1
            local_problems = decomposition.project(requirements)
            if local_problems is None:
                results["crossing_cluster_rejections"] += 1
                continue
            for p, required in zip(decomposition.networks, local_problems, strict=True):
                tree = local_target(p, required)
                atoms = frozenset(p.labels.values())
                expected = required | {frozenset([atom]) for atom in atoms} | {atoms}
                assert walk_clusters(tree, {}) == expected
                results["local_targets_reconstructed"] += 1
    print(json.dumps(results, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
