"""Find every block of an agreement forest that can receive the root marker.

Children are node IDs in bottom-up order. Leaves have no children and carry
their block ID. The caller supplies a valid agreement forest on the two trees.
"""
from collections import Counter


def visible_blocks(children, leaf_block):
    total = Counter(leaf_block.values())
    owner = [None] * len(children)
    active = [None] * len(children)
    for v, sons in enumerate(children):
        if not sons:
            block, count = leaf_block[v], 1
        else:
            incoming = [active[u] for u in sons if active[u] is not None]
            if not incoming:
                continue
            block = incoming[0][0]
            if any(color != block for color, _ in incoming):
                raise ValueError("spans of different blocks overlap")
            count = sum(k for _, k in incoming)
        owner[v] = block
        if count < total[block]:
            active[v] = block, count

    seen = set()
    todo = [len(children) - 1]
    while todo:
        v = todo.pop()
        if owner[v] is None:
            todo.extend(children[v])
        else:
            seen.add(owner[v])
    return seen


def common_receivers(first, second):
    return visible_blocks(*first) & visible_blocks(*second)
