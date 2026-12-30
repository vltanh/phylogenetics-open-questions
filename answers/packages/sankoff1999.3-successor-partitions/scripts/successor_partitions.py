"""Exact successor configuration weights and quartet reconstruction."""

from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import cache
from itertools import combinations, product
from math import factorial, prod


def configuration(states):
    """Represent a partition as sorted nonzero leaf bitsets."""
    blocks = {}
    for leaf, state in enumerate(states):
        blocks[state] = blocks.get(state, 0) | (1 << leaf)
    return tuple(sorted(blocks.values()))


@cache
def partitions(size):
    if size == 0:
        return ((),)
    leaf = 1 << (size - 1)
    output = []
    for prev in partitions(size - 1):
        output.append(prev + (leaf,))
        for i, block in enumerate(prev):
            output.append(tuple(sorted(prev[:i] + (block | leaf,) + prev[i + 1:])))
    return tuple(output)


def refines(fine, coarse):
    return all(any((part & block) == part for block in coarse) for part in fine)


def falling(k, blocks):
    return prod(k - i for i in range(blocks))


def _root_tree(size, edges):
    neighbors = defaultdict(list)
    for u, v, weight in edges:
        weight = F(weight)
        if not 0 <= weight <= 1:
            raise ValueError("retention probabilities must lie in the unit interval")
        neighbors[u].append((v, weight))
        neighbors[v].append((u, weight))
    if not neighbors or not set(range(size)) <= set(neighbors):
        raise ValueError("expected all labelled leaves")
    if {node for node in neighbors if len(neighbors[node]) == 1} != set(range(size)):
        raise ValueError("the labels must be exactly the degree-one vertices")
    root = next(iter(neighbors))
    parent = {root: None}
    order = [root]
    children = {node: [] for node in neighbors}
    for node in order:
        for v, weight in neighbors[node]:
            if v == parent[node]:
                continue
            if v in parent:
                raise ValueError("expected a tree")
            parent[v] = node
            children[node].append((v, weight))
            order.append(v)
    if len(order) != len(neighbors) or sum(map(len, neighbors.values())) != 2 * (len(order) - 1):
        raise ValueError("expected a connected tree with no duplicate edges")
    return order, children


def forest_partitions(size, weighted_edges):
    """Compute exact forest partition probabilities by subtree recursion."""
    order, children = _root_tree(size, weighted_edges)
    stored = {}
    for node in reversed(order):
        distribution = {((), 1 << node if 0 <= node < size else 0): F(1)}
        for child, retention in children[node]:
            combined = defaultdict(F)
            for (closed, root), mass in distribution.items():
                for (child_closed, child_root), child_mass in stored[child].items():
                    blocks = closed + child_closed
                    weight = mass * child_mass
                    if retention:
                        combined[tuple(sorted(blocks)), root | child_root] += weight * retention
                    if retention < 1:
                        removed = blocks + ((child_root,) if child_root else ())
                        combined[tuple(sorted(removed)), root] += weight * (1 - retention)
            distribution = combined
            del stored[child]
        stored[node] = distribution
    result = defaultdict(F)
    for (closed, root), weight in stored[order[0]].items():
        blocks = closed + ((root,) if root else ())
        result[tuple(sorted(blocks))] += weight
    return dict(result)


def compatible_partitions(size, edges):
    """The support with all retentions strictly between zero and one."""
    return set(forest_partitions(size, [(u, v, F(1, 2)) for u, v in edges]))


def configuration_probabilities(size, alphabet, forest):
    """Return normalized configuration probabilities on observable partitions."""
    scaled = {partition: weight / alphabet ** len(partition)
              for partition, weight in forest.items()}
    return {
        pattern: sum(weight for pi, weight in scaled.items() if refines(pi, pattern))
        for pattern in partitions(size) if len(pattern) <= alphabet
    }


def _subpartitions(block):
    labels = tuple(i for i in range(block.bit_length()) if (1 << i) & block)
    for local in partitions(len(labels)):
        restored = tuple(
            sum(1 << label for i, label in enumerate(labels) if part & (1 << i))
            for part in local
        )
        yield restored, (-1) ** (len(local) - 1) * factorial(len(local) - 1)


def mobius_coefficients(coarse):
    """Enumerate the nonzero coefficients by refining each block independently."""
    for factors in product(*(_subpartitions(block) for block in coarse)):
        yield (tuple(sorted(part for refined, _ in factors for part in refined)),
               prod(coefficient for _, coefficient in factors))


def invariant_basis(size, alphabet, tree_edges):
    if alphabet < size:
        raise ValueError("the complete Möbius basis requires at least as many states as leaves")
    supported = compatible_partitions(size, tree_edges)
    return {
        coarse: dict(mobius_coefficients(coarse))
        for coarse in partitions(size) if coarse not in supported
    }


def evaluate(probabilities, coefficients):
    return sum(probabilities[config] * weight for config, weight in coefficients.items())


def successor_slots(genomes):
    """Convert circular signed orders on one common gene set to aligned slots."""
    if not genomes:
        raise ValueError("at least one circular genome is required")
    common = {abs(gene) for gene in genomes[0]}
    if len(common) < 3 or 0 in common:
        raise ValueError("expected at least three nonzero gene identifiers")
    maps = []
    for genome in genomes:
        if {abs(gene) for gene in genome} != common or len(genome) != len(common):
            raise ValueError("each genome must contain each absolute gene identifier once")
        lookup = {}
        for i, focal in enumerate(genome):
            lookup[focal] = genome[(i + 1) % len(genome)]
            lookup[-focal] = -genome[i - 1]
        maps.append(lookup)
    return tuple(tuple(lookup[slot] for lookup in maps) for gene in sorted(common)
                 for slot in (gene, -gene))


def split(pair_a, pair_b):
    return tuple(sorted((tuple(sorted(pair_a)), tuple(sorted(pair_b)))))


def quartet_pairings(quartet):
    a, b, c, d = quartet
    return (split((a, b), (c, d)), split((a, c), (b, d)), split((a, d), (b, c)))


def quartet_scores(slots, size, alphabet):
    """Compute empirical normalized score for each of the three quartet pairings."""
    if size < 4 or alphabet < 4 or not slots or any(len(slot) != size for slot in slots):
        raise ValueError("expected at least four leaves and successor states with nonempty aligned slots")
    if any(len(set(slot)) > alphabet for slot in slots):
        raise ValueError("a slot contains more distinct successors than the specified alphabet")
    results = {}
    for quartet in combinations(range(size), 4):
        counts = Counter(configuration(slot[leaf] for leaf in quartet) for slot in slots)
        normalized = {
            config: F(counts[config], len(slots) * falling(alphabet, len(config)))
            for config in partitions(4)
        }
        index = {leaf: i for i, leaf in enumerate(quartet)}
        results[quartet] = {
            shape: evaluate(normalized, dict(mobius_coefficients(tuple(sorted(
                sum(1 << index[leaf] for leaf in side) for side in shape
            )))))
            for shape in quartet_pairings(quartet)
        }
    return results


def topology_quartets(size, edges):
    if size < 3:
        raise ValueError("expected at least three leaves")
    edges = tuple(edges)
    _root_tree(size, ((u, v, 1) for u, v in edges))
    neighbors = defaultdict(list)
    for u, v in edges:
        neighbors[u].append(v)
        neighbors[v].append(u)
    if any(len(adjacent) != 3 for node, adjacent in neighbors.items() if node not in range(size)):
        raise ValueError("expected a binary unrooted tree")
    distances = {}
    for leaf in range(size):
        distance = {leaf: 0}
        pending = [leaf]
        for v in pending:
            for w in neighbors[v]:
                if w not in distance:
                    distance[w] = distance[v] + 1
                    pending.append(w)
        distances[leaf] = distance
    return {
        quartet: min(quartet_pairings(quartet), key=lambda q:
                     sum(distances[u][v] for u, v in q))
        for quartet in combinations(range(size), 4)
    }


def reconstruct_quartets(size, quartets):
    """Use a complete binary quartet table and reject any inconsistency."""
    expected = set(combinations(range(size), 4))
    if size < 3 or set(quartets) != expected:
        raise ValueError("expected a complete quartet table on at least three leaves")
    violations = dict.fromkeys(combinations(range(size), 2), 0)

    def update(quartet, change):
        matching = quartets[quartet]
        if matching not in quartet_pairings(quartet):
            raise ValueError("quartet split does not match its labels")
        for pair in combinations(quartet, 2):
            if pair not in matching:
                violations[pair] += change

    for quartet in quartets:
        update(quartet, 1)
    active = list(range(size))
    removed = []
    while len(active) > 3:
        cherry = next((pair for pair in combinations(active, 2) if not violations[pair]), None)
        if cherry is None:
            raise ValueError("incompatible quartet table")
        survivor, drop = cherry
        active.remove(drop)
        for others in combinations(active, 3):
            update(tuple(sorted((drop,) + others)), -1)
        removed.append((survivor, drop))
    edges = [(leaf, size) for leaf in active]
    for new_vertex, (survivor, drop) in enumerate(reversed(removed), start=size + 1):
        old_edge = next(edge for edge in edges if survivor in edge)
        neighbor = next(vertex for vertex in old_edge if vertex != survivor)
        edges.remove(old_edge)
        edges.extend(((neighbor, new_vertex), (survivor, new_vertex), (drop, new_vertex)))
    if topology_quartets(size, edges) != quartets:
        raise ValueError("incompatible quartet table")
    return tuple(edges)


if __name__ == "__main__":
    tree = ((0, 6), (1, 6), (6, 7), (2, 7), (7, 8), (3, 8), (8, 9), (4, 9), (5, 9))
    quartets = topology_quartets(6, tree)
    print("Six-leaf invariant count", len(invariant_basis(6, 72, tree)))
    print("Reconstructed edges", reconstruct_quartets(6, quartets))
