#!/usr/bin/env python3
"""Exact common soft-cluster closure and reduction.

Input JSON: {"trees": [["a", ["b", "c"]], [["a", "b"], "c"]]}.
A leaf is a string; an internal tree is a list of at least two children.
The complete trees must have the same distinct leaf labels.
This implementation is independently checked Python, not extracted Lean.
"""

import argparse
from collections import deque
from itertools import combinations
import json
from pathlib import Path


def compatible(a, b):
    return not (a & b) or not (a & ~b) or not (b & ~a)


def close(n, family, seed, certificate=False):
    """Worklist least compatible superset; every taxon is added at most once.

    Counts avoid repeated intersections: at most m*n membership updates,
    m*(n+1) compatibility tests and m queue pops. Bit masks are the I/O
    representation; these bounds count indexed taxon/cluster operations.
    """
    universe = (1 << n) - 1
    if seed & ~universe or any(c & ~universe for c in family):
        raise ValueError("cluster outside the taxon universe")
    family = list(dict.fromkeys(family))
    sizes = [c.bit_count() for c in family]
    inside = [(c & seed).bit_count() for c in family]
    scheduled = [False] * len(family)
    queue = deque()
    current = seed
    size = seed.bit_count()
    tests = updates = pops = 0
    trace = []

    def enqueue_crossed():
        nonlocal tests
        for j in range(len(family)):
            tests += 1
            if not scheduled[j] and 0 < inside[j] < sizes[j] and inside[j] < size:
                scheduled[j] = True
                queue.append(j)

    enqueue_crossed()
    while queue:
        j = queue.popleft()
        pops += 1
        c = family[j]
        if compatible(current, c):
            continue
        before = current
        added = c & ~current
        trace.append({"before": before, "input": c, "after": before | c})
        while added:
            bit = added & -added
            added ^= bit
            current |= bit
            size += 1
            for k, cluster in enumerate(family):
                updates += 1
                inside[k] += bool(cluster & bit)
            enqueue_crossed()
    assert all(compatible(current, c) for c in family)
    if certificate:
        return current, {"trace": trace, "membership_updates": updates,
                         "compatibility_tests": tests, "queue_pops": pops}
    return current


def pair_candidates(n, family):
    return sorted({close(n, family, (1 << a) | (1 << b))
                   for a, b in combinations(range(n), 2)},
                  key=lambda c: (c.bit_count(), c))


def minimal_clusters(n, family):
    candidates = pair_candidates(n, family)
    return [c for c in candidates if not any(d != c and not (d & ~c) for d in candidates)]


def reduce_greedily(n, family):
    """Repeatedly collapse a minimum nontrivial common soft cluster.

    Returned clusters are expanded to the original taxon universe.
    The all-taxa cluster is included as the final reduction.
    """
    blocks = [1 << i for i in range(n)]
    current_family = list(dict.fromkeys(family))
    reductions = []
    while len(blocks) > 1:
        selected = pair_candidates(len(blocks), current_family)[0]
        indices = [i for i in range(len(blocks)) if selected & (1 << i)]
        expanded = 0
        for i in indices:
            expanded |= blocks[i]
        reductions.append(expanded)
        new_blocks = [b for i, b in enumerate(blocks) if i not in indices] + [expanded]
        position = {}
        for old, block in enumerate(blocks):
            position[old] = len(new_blocks) - 1 if old in indices else new_blocks.index(block)
        quotient = []
        for c in current_family:
            image = 0
            for i in range(len(blocks)):
                if c & (1 << i):
                    image |= 1 << position[i]
            quotient.append(image)
        current_family = list(dict.fromkeys(quotient))
        blocks = new_blocks
    return reductions


def tree_labels(tree):
    if isinstance(tree, str):
        return [tree]
    if not isinstance(tree, list) or len(tree) < 2:
        raise ValueError("each internal tree node must have at least two children")
    result = []
    for child in tree:
        result.extend(tree_labels(child))
    return result


def tree_clusters(tree, index):
    result = []

    def visit(node):
        if isinstance(node, str):
            mask = 1 << index[node]
        else:
            mask = 0
            for child in node:
                mask |= visit(child)
        result.append(mask)
        return mask

    visit(tree)
    return result


def solve(data):
    trees = data["trees"]
    if not trees:
        raise ValueError("supply at least one complete rooted tree")
    labels = sorted(tree_labels(trees[0]))
    if len(labels) != len(set(labels)):
        raise ValueError("a tree repeats a leaf label")
    for tree in trees:
        leaves = tree_labels(tree)
        if sorted(leaves) != labels or len(leaves) != len(set(leaves)):
            raise ValueError("all trees must have the same distinct leaf labels")
    index = {a: i for i, a in enumerate(labels)}
    family = sorted(set(c for tree in trees for c in tree_clusters(tree, index)))
    decode = lambda c: [a for i, a in enumerate(labels) if c & (1 << i)]
    candidates = pair_candidates(len(labels), family)
    minimal = minimal_clusters(len(labels), family)
    reductions = reduce_greedily(len(labels), family)
    return {"taxa": labels, "input_trees": len(trees), "input_clusters": len(family),
            "minimum_size": candidates[0].bit_count() if candidates else None,
            "minimum_clusters": [decode(c) for c in candidates
                                 if c.bit_count() == candidates[0].bit_count()],
            "inclusion_minimal_clusters": [decode(c) for c in minimal],
            "reduction_sequence": [decode(c) for c in reductions],
            "reductions_including_final_root": len(reductions)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))
