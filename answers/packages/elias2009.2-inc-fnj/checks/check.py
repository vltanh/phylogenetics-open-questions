"""Deterministic topology checks and benchmark for the reference implementation."""

from itertools import combinations
from math import exp, inf
from random import Random
from time import perf_counter

from inc_fnj import (add_edge, constraint_split, disjoint_cliques, fnj, jc_distances,
                      minimum_spanning_order, permitted, reconstruct, rooted_order)


def binary_trees(n):
    if n == 3:
        yield [(0, -1), (1, -1), (2, -1)]
        return
    for old in binary_trees(n - 1):
        new = 2 - n
        for i, (u, v) in enumerate(old):
            yield old[:i] + old[i+1:] + [(u, new), (v, new), (n-1, new)]


def random_tree(n, rng, mode):
    edges = [(0, -1), (1, -1), (2, -1)]
    for x in range(3, n):
        if mode == "path":
            i = next(i for i, pair in enumerate(edges) if x-1 in pair)
        else:
            i = rng.randrange(len(edges))
        a, b = edges.pop(i)
        u = 1-x
        edges.extend([(a, u), (b, u), (x, u)])
    return edges



def balanced_tree(n):
    edges = []
    next_internal = -1

    def build(leaves):
        nonlocal next_internal
        if len(leaves) == 1:
            return leaves[0]
        node = next_internal
        next_internal -= 1
        middle = len(leaves) // 2
        edges.append((node, build(leaves[:middle])))
        edges.append((node, build(leaves[middle:])))
        return node

    middle = n // 2
    edges.append((build(list(range(middle))), build(list(range(middle, n)))))
    return edges


def topology(edges):
    tree = {}
    for a, b in edges:
        add_edge(tree, a, b)
    return tree


def splits(tree, leaves):
    start = min(leaves)
    parent, order = rooted_order(tree, start)
    taxon_bit = {a: 1 << i for i, a in enumerate(sorted(leaves))}
    all_bits = sum(taxon_bit.values())
    subtotals = {a: taxon_bit.get(a, 0) for a in tree}
    found = set()
    for u in reversed(order[1:]):
        bits = subtotals[u]
        bit_count = bits.bit_count()
        if 1 < bit_count < len(leaves)-1:
            found.add(min(bits, all_bits ^ bits))
        subtotals[parent[u]] |= bits
    return found


def additive(edges, n):
    tree = topology((a, b) for a, b, _ in edges)
    lengths = {frozenset((a, b)): w for a, b, w in edges}
    result = [[0] * n for _ in range(n)]
    for a in range(n):
        parent, order = rooted_order(tree, a)
        length = {a: 0}
        for x in order[1:]:
            p = parent[x]
            length[x] = length[p] + lengths[frozenset((x, p))]
        for b in range(a + 1, n):
            result[a][b] = result[b][a] = length[b]
    return result


def corrupted(model, rng):
    n = len(model)
    result = [row[:] for row in model]
    _, _, q0 = minimum_spanning_order(model)
    cutoff = 8 * (q0 + 0.49)
    changed = 0
    for a, b in combinations(range(n), 2):
        if model[a][b] > cutoff + 1:
            result[a][b] = result[b][a] = inf if (a+b) % 2 else cutoff + 1
            changed += 1
        else:
            result[a][b] = result[b][a] = model[a][b] + rng.randint(-49, 49) * 0.01
    return result, changed


def exhaustive():
    rng = Random(1847362)
    cases = 0
    for n in range(4, 8):
        for edges in binary_trees(n):
            model = additive([(a, b, rng.randint(1, 4)) for a, b in edges], n)
            source = topology(edges)
            expected = splits(source, set(range(n)))
            observed, _ = corrupted(model, rng)
            for cap in (None, 4):
                got, _, _ = reconstruct(observed, cap=cap)
                assert splits(got, set(range(n))) == expected
                cases += 1
    print(f"{cases:,} labelled-tree reconstructions from perturbed matrices")


def check_projection():
    rng = Random(130419)
    cases = 0
    for n in range(6, 16):
        tree = topology(random_tree(n, rng, "random"))
        for _ in range(36):
            present = set(rng.sample(range(n), rng.randint(3, n)))
            x = n
            all_edges = sorted((a, b) for a in tree for b in tree[a] if a < b)
            chosen = rng.choice(all_edges)
            edge_trees = {}
            for a, b in all_edges:
                with_x = {u: set(links) for u, links in tree.items()}
                with_x[a].remove(b)
                with_x[b].remove(a)
                internal = min(tree)-1
                for u in (a, b, x):
                    add_edge(with_x, internal, u)
                edge_trees[a, b] = with_x
            reference = edge_trees[chosen]
            expected = splits(reference, present | {x})
            brute = {e for e, t in edge_trees.items() if splits(t, present | {x}) == expected}
            assert permitted(tree, constraint_split(reference, x, present)) == brute
            cases += 1
    print(f"{cases} constraint projection comparisons against exhaustive insertions")


def distorted_and_workload():
    rng = Random(781392)
    cases = corruptions = 0
    for n in (24, 40, 80, 160):
        for mode in ("random", "path"):
            for _ in range(8):
                edges = random_tree(n, rng, mode)
                model = additive([(a, b, rng.randint(1, 3)) for a, b in edges], n)
                observed, changed = corrupted(model, rng)
                result, _, _ = reconstruct(observed)
                expected = splits(topology(edges), set(range(n)))
                assert splits(result, set(range(n))) == expected
                cases += 1
                corruptions += changed
    assert corruptions > 1000
    print(f"{cases} larger topology checks, {corruptions:,} deliberately inaccurate long pairs")

    n = 512
    edges = random_tree(n, rng, "path")
    model = additive([(a, b, 1) for a, b in edges], n)
    observed, changed = corrupted(model, rng)
    start = perf_counter()
    result, groups, calls = reconstruct(observed)
    elapsed = perf_counter() - start
    assert splits(result, set(range(n))) == splits(topology(edges), set(range(n)))
    print(f"{n} taxa with {changed:,} corrupt long pairs and {len(groups)} cliques "
          f"(max {max(groups)}): {calls:,} FNJ scores in {elapsed:.3f}s")

    n = 384
    edges = balanced_tree(n)
    model = additive([(a, b, 1 + rng.random()) for a, b in edges], n)
    _, _, q0 = minimum_spanning_order(model)
    assert list(disjoint_cliques(model, 8 * q0)) == [list(range(n))]
    for use_fnj in (True, False):
        start = perf_counter()
        tree, calls = fnj(model, list(range(n)), use_fnj)
        elapsed = perf_counter() - start
        assert splits(tree, set(range(n))) == splits(topology(edges), set(range(n)))
        name = "FNJ" if use_fnj else "full NJ"
        print(f"{n} taxa in one clique: {name} used {calls:,} scores in {elapsed:.3f}s")


def synthetic_sites():
    rng = Random(3847291)
    n = 24
    model = random_tree(n, rng, "path")
    tree = topology(model)
    parent, order = rooted_order(tree, -1)
    results = []
    for _ in range(5):
        alignment = {-1: [rng.randrange(4) for _ in range(14000)]}
        for x in order[1:]:
            probability_change = 0.75 * (1 - exp(-4 * rng.uniform(0.09, 0.125) / 3))
            alignment[x] = [(state + rng.randrange(1, 4)) % 4
                            if rng.random() < probability_change else state
                            for state in alignment[parent[x]]]
        observed = jc_distances([alignment[x] for x in range(n)])
        reconstructed, groups, _ = reconstruct(observed, cap=8)
        assert len(groups) >= 3
        results.append(len(splits(reconstructed, set(range(n))) ^ splits(tree, set(range(n)))) // 2)
    assert not any(results), results
    print(f"{len(results)} exact synthetic JC4 tree reconstructions from 14,000 sites")


if __name__ == "__main__":
    exhaustive()
    check_projection()
    distorted_and_workload()
    synthetic_sites()
