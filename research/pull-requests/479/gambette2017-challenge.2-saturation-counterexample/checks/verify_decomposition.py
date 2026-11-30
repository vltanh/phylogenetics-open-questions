"""Enumerate networks by their rooted tree and gall components."""

from functools import cache
from itertools import combinations, permutations, product


def partitions(labels):
    if not labels:
        yield ()
        return
    first, *rest = labels
    for blocks in partitions(rest):
        yield ((first,), *blocks)
        for index, block in enumerate(blocks):
            yield ((first, *block), *blocks[:index], *blocks[index + 1 :])


@cache
def networks(labels):
    if len(labels) == 1:
        return (labels[0],)

    result = []
    for blocks in partitions(labels):
        if len(blocks) == 2:
            result.extend(product(*(networks(block) for block in blocks)))
        if len(blocks) < 3:
            continue
        for *side_blocks, child_block in permutations(blocks):
            for split in range(len(side_blocks) + 1):
                left_blocks = side_blocks[:split]
                right_blocks = side_blocks[split:]
                if left_blocks > right_blocks:
                    continue
                for *sides, child in product(
                    *(networks(block) for block in (*side_blocks, child_block))
                ):
                    result.append((tuple(sides[:split]), tuple(sides[split:]), child))
    return tuple(result)


def arm_tree(side_leaves, child):
    for side_leaf in reversed(side_leaves):
        child = side_leaf if child is None else (side_leaf, child)
    return child


@cache
def displayed_trees(network):
    if isinstance(network, int):
        return (network,)
    if len(network) == 2:
        return tuple(product(*(displayed_trees(side) for side in network)))

    left, right, child = network
    trees = []
    for left_trees, right_trees, child_tree in product(
        product(*(displayed_trees(side) for side in left)),
        product(*(displayed_trees(side) for side in right)),
        displayed_trees(child),
    ):
        for attach_left in (True, False):
            a = arm_tree(left_trees, child_tree if attach_left else None)
            b = arm_tree(right_trees, None if attach_left else child_tree)
            trees.append(b if a is None else a if b is None else (a, b))
    return tuple(trees)


def rooted_triplets(tree):
    if isinstance(tree, int):
        return (tree,), set()
    left, left_triplets = rooted_triplets(tree[0])
    right, right_triplets = rooted_triplets(tree[1])
    triplets = left_triplets | right_triplets
    for side, other in ((left, right), (right, left)):
        triplets.update((a, b, c) for a, b in combinations(sorted(side), 2) for c in other)
    return left + right, triplets


def check(labels, defining_triplets, expected):
    candidates = networks(labels)
    assert len(candidates) == len(set(candidates))
    passing = []
    for network in candidates:
        displayed = set().union(*(rooted_triplets(tree)[1] for tree in displayed_trees(network)))
        if defining_triplets <= displayed:
            passing.append(network)
    assert passing == [expected], passing
    print(f"{len(labels)} taxa: {len(candidates)} networks, one compatible network")


if __name__ == "__main__":
    core = {(0, 2, 4), (0, 4, 3), (2, 4, 0), (3, 4, 2)}
    check((0, 2, 3, 4), core, ((0, 2), (3,), 4))
    check((0, 1, 2, 3, 4), core | {(0, 1, 2)}, (((0, 1), 2), (3,), 4))
