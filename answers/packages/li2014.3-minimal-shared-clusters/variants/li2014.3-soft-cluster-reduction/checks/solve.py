"""Exact common soft-cluster closure and reduction.

Each leaf in the input is a string. Each internal tree is a list of children.
All trees must have the same distinct leaf labels.
"""

import argparse
import json
from collections import deque
from itertools import combinations
from pathlib import Path


def compatible(a, b):
    return not (a & b) or not (a & ~b) or not (b & ~a)


def close(n, family, seed, certificate=False):
    """Worklist least compatible superset.

    The trace counts indexed taxon and cluster operations.
    """
    family = list(dict.fromkeys(family))
    universe = (1 << n) - 1
    if seed & ~universe or any(c & ~universe for c in family):
        raise ValueError("cluster outside the taxon universe")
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
        return current, {
            "trace": trace,
            "membership_updates": updates,
            "compatibility_tests": tests,
            "queue_pops": pops,
        }
    return current


def pair_candidates(n, family):
    family = tuple(family)
    return sorted(
        {close(n, family, (1 << a) | (1 << b)) for a, b in combinations(range(n), 2)},
        key=lambda c: (c.bit_count(), c),
    )


def minimal_clusters(n, family):
    candidates = pair_candidates(n, family)
    return [
        c for c in candidates if not any(d != c and not (d & ~c) for d in candidates)
    ]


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
            position[old] = (
                len(new_blocks) - 1 if old in indices else new_blocks.index(block)
            )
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


def postorder(tree):
    """Yield descendants before their parent. Reject unary nodes."""
    stack = [(tree, False)]
    while stack:
        node, visited = stack.pop()
        if visited or isinstance(node, str):
            yield node
        elif not isinstance(node, list) or len(node) < 2:
            raise ValueError("each internal tree node must have at least two children")
        else:
            stack.append((node, True))
            stack.extend((child, False) for child in reversed(node))


def tree_labels(tree):
    return [node for node in postorder(tree) if isinstance(node, str)]


def tree_clusters(tree, index):
    result, pending = [], []
    for node in postorder(tree):
        if isinstance(node, str):
            mask = 1 << index[node]
        else:
            mask = 0
            for _ in node:
                mask |= pending.pop()
        pending.append(mask)
        result.append(mask)
    return result


def profile(data):
    trees = data.get("trees") if isinstance(data, dict) else None
    if not isinstance(trees, list) or not trees:
        raise ValueError("supply a list of complete rooted trees")
    labels = sorted(tree_labels(trees[0]))
    if len(labels) != len(set(labels)):
        raise ValueError("a tree repeats a leaf label")
    for tree in trees[1:]:
        if sorted(tree_labels(tree)) != labels:
            raise ValueError("all trees must have the same distinct leaf labels")
    return trees, labels, {label: i for i, label in enumerate(labels)}


def solve(data):
    trees, labels, index = profile(data)
    family = sorted({c for tree in trees for c in tree_clusters(tree, index)})

    def decode(c):
        return [a for i, a in enumerate(labels) if c & (1 << i)]

    candidates = pair_candidates(len(labels), family)
    minimal = minimal_clusters(len(labels), family)
    reductions = reduce_greedily(len(labels), family)
    return {
        "taxa": labels,
        "input_trees": len(trees),
        "input_clusters": len(family),
        "minimum_size": candidates[0].bit_count() if candidates else None,
        "minimum_clusters": [
            decode(c) for c in candidates if c.bit_count() == candidates[0].bit_count()
        ],
        "inclusion_minimal_clusters": [decode(c) for c in minimal],
        "reduction_sequence": [decode(c) for c in reductions],
        "reductions_including_final_root": len(reductions),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(solve(json.loads(args.input.read_text())), indent=2))
