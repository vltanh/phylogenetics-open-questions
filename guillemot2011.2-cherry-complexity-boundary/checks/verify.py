#!/usr/bin/env python3
"""Independent finite audit using literal binary trees, leaf paths and LCAs.

No graph-to-tree equivalence is assumed when computing tree feasibility.
All arithmetic is integral. This is a bounded audit, not a uniform proof.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from pathlib import Path


N = 4
ANCHOR = N
ARCS = tuple((u, v) for u in range(N) for v in range(N) if u != v)
ARC_ID = {edge: i for i, edge in enumerate(ARCS)}
ALL = (1 << N) - 1


@cache
def binary_trees(leaves):
    """All nonplane rooted binary trees on distinct occurrence identifiers."""
    if len(leaves) == 1:
        return (leaves[0],)
    result = []
    first, rest = leaves[0], leaves[1:]
    for mask in range(1 << len(rest)):
        left = (first,) + tuple(x for i, x in enumerate(rest) if mask >> i & 1)
        right = tuple(x for i, x in enumerate(rest) if not mask >> i & 1)
        if not right:
            continue
        result.extend((a, b) for a in binary_trees(left) for b in binary_trees(right))
    return tuple(result)


def leaf_paths(tree, prefix=()):
    if isinstance(tree, int):
        return [(tree, prefix)]
    return leaf_paths(tree[0], prefix + (0,)) + leaf_paths(tree[1], prefix + (1,))


def cherries(tree):
    if isinstance(tree, int):
        return 0
    if all(isinstance(child, int) for child in tree):
        return 1
    return sum(cherries(child) for child in tree)


def lca_depth(a, b):
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y:
            return i
    return min(len(a), len(b))


def occurrences(tree, labels=None):
    result = {}
    for occurrence, path in leaf_paths(tree):
        label = occurrence if labels is None else labels[occurrence]
        result.setdefault(label, []).append(path)
    return result


def displays(occ, x, y, z):
    return any(lca_depth(p, r) == lca_depth(q, r) < lca_depth(p, q)
               for p in occ[x] for q in occ[y] for r in occ[z])


def anchor_mask(occ):
    return sum(1 << i for i, (u, v) in enumerate(ARCS)
               if displays(occ, ANCHOR, u, v))


def topological_order(graph, vertices):
    remaining, result = set(vertices), []
    while remaining:
        sources = [v for v in sorted(remaining)
                   if all(u == v or not (graph >> ARC_ID[u, v] & 1)
                          for u in remaining)]
        if not sources:
            return None
        v = sources[0]
        remaining.remove(v)
        result.append(v)
    return result


@cache
def acyclic(graph, vertices_mask):
    return topological_order(graph, [v for v in range(N) if vertices_mask >> v & 1]) is not None


def partitions(vertices):
    if not vertices:
        yield ()
        return
    first, *rest = vertices
    for partition in partitions(rest):
        yield ((first,),) + partition
        for i, block in enumerate(partition):
            yield partition[:i] + ((first,) + block,) + partition[i + 1:]


PARTITIONS = tuple(sorted(partitions(list(range(N))), key=len))


@cache
def best_coloring(graph):
    for partition in PARTITIONS:
        if all(acyclic(graph, sum(1 << v for v in block)) for block in partition):
            return partition
    raise AssertionError("Singleton color classes must work for a loopless digraph")


def feedback_vertex_number(graph):
    return min(N - mask.bit_count() for mask in range(1 << N) if acyclic(graph, mask))


def chain(word, base):
    for label in reversed(word):
        base = (label, base)
    return base


def tree_from_coloring(graph, partition):
    arms = [chain(list(reversed(topological_order(graph, block))), ANCHOR)
            for block in partition]
    tree = arms[-1]
    for arm in reversed(arms[:-1]):
        tree = (arm, tree)
    return tree


def superset_min(values):
    result = values[:]
    for bit in range(len(ARCS)):
        for mask in range(1 << len(ARCS)):
            if not (mask >> bit & 1):
                result[mask] = min(result[mask], result[mask | (1 << bit)])
    return result


def check_nearest_anchor(occ, graph, duplication_count):
    """Check the literal nearest-anchor coloring for each enumerated tree."""
    assignment, height = {}, {}
    repeated = []
    for u in range(N):
        if len(occ[u]) > 1:
            repeated.append(u)
            assignment[u], height[u] = ("repeated", u), 0
        else:
            index = max(range(len(occ[ANCHOR])),
                        key=lambda i: lca_depth(occ[u][0], occ[ANCHOR][i]))
            assignment[u] = ("anchor", index)
            height[u] = lca_depth(occ[u][0], occ[ANCHOR][index])
    for i, (u, v) in enumerate(ARCS):
        if graph >> i & 1 and assignment[u] == assignment[v]:
            assert height[v] < height[u]
    assert len(occ[ANCHOR]) + len(repeated) <= duplication_count + 1


def check_common_anchor():
    total_masks = 1 << len(ARCS)
    all_shapes = [2] * total_masks
    two_cherries = [2] * total_masks
    one_cherry = [2] * total_masks
    tree_count = 0
    for duplication in (0, 1):
        labels_choices = [tuple(range(N + 1))] if duplication == 0 else [
            tuple(range(N + 1)) + (repeated,) for repeated in range(N + 1)]
        for labels in labels_choices:
            for tree in binary_trees(tuple(range(len(labels)))):
                tree_count += 1
                occ = occurrences(tree, labels)
                mask, cherry_count = anchor_mask(occ), cherries(tree)
                assert sum(len(v) - 1 for v in occ.values()) == duplication
                check_nearest_anchor(occ, mask, duplication)
                all_shapes[mask] = min(all_shapes[mask], duplication)
                if cherry_count <= 2:
                    two_cherries[mask] = min(two_cherries[mask], duplication)
                if cherry_count <= 1:
                    one_cherry[mask] = min(one_cherry[mask], duplication)
    all_shapes, two_cherries, one_cherry = map(superset_min,
        (all_shapes, two_cherries, one_cherry))
    histogram = Counter()
    for graph in range(total_masks):
        coloring = best_coloring(graph)
        chi = len(coloring)
        histogram[chi] += 1
        expected = chi <= 2
        assert (all_shapes[graph] <= 1) == expected
        assert (two_cherries[graph] <= 1) == expected
        assert (one_cherry[graph] <= 1) == (feedback_vertex_number(graph) <= 1)
        tree = tree_from_coloring(graph, coloring)
        occ = occurrences(tree)
        assert anchor_mask(occ) & graph == graph
        assert all(len(occ[v]) == 1 for v in range(N))
        assert len(occ[ANCHOR]) == chi
        assert sum(len(v) - 1 for v in occ.values()) == chi - 1
        assert cherries(tree) <= chi
    assert tree_count == 4830
    return {"digraphs": total_masks, "actual_binary_mul_trees": tree_count,
            "nearest_anchor_colorings": tree_count,
            "normal_form_constructions": total_masks,
            "dichromatic_histogram": dict(sorted(histogram.items())),
            "all_shape_budget_one_equivalence": True,
            "two_cherry_budget_one_equivalence": True,
            "one_cherry_budget_one_equivalence": True}


def check_caterpillar_profiles():
    """All rooted-triplet profiles on four taxa, computed via actual tree LCAs."""
    triples = tuple((x, y, z) for x, y in combinations(range(N), 2)
                    for z in range(N) if z not in (x, y))
    values = [N] * (1 << len(triples))
    words = 0
    for length in range(N, 2 * N):
        for word in product(range(N), repeat=length):
            if len(set(word)) != N:
                continue
            words += 1
            tree = chain(word[:-1], word[-1])
            occ = occurrences(tree)
            assert cherries(tree) == 1
            mask = sum(1 << i for i, triple in enumerate(triples) if displays(occ, *triple))
            values[mask] = min(values[mask], length - N)
    values = superset_min(values)
    for profile in range(1 << len(triples)):
        graph = 0
        for i, (x, y, z) in enumerate(triples):
            if profile >> i & 1:
                graph |= (1 << ARC_ID[z, x]) | (1 << ARC_ID[z, y])
        assert values[profile] == feedback_vertex_number(graph)
    assert words == 10224
    return {"profiles": 1 << len(triples), "complete_leaf_words": words,
            "minimum_duplications_equals_dfvs": True,
            "maximal_profile_minimum": values[-1]}


def main():
    report = {"status": "passed", "method": "literal binary leaf paths and LCA depths",
              "common_anchor": check_common_anchor(),
              "caterpillar": check_caterpillar_profiles(),
              "lean_compiled": False, "scope": "finite audit; uniform proof is separate"}
    text = json.dumps(report, indent=2, sort_keys=True) + "\n"
    Path(__file__).with_name("verification.json").write_text(text)
    print(text, end="")


if __name__ == "__main__":
    main()
