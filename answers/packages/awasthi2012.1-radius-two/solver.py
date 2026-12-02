"""Construct a binary Hamming Steiner tree for an observed radius-two centre."""

import json
import sys
from collections import deque


def approximate_cover(edges):
    adjacent = {}
    for u, v in edges:
        adjacent.setdefault(u, set()).add(v)
        adjacent.setdefault(v, set()).add(u)
    cover = set()
    seen = set()
    for start in adjacent:
        if start in seen:
            continue
        stack = [start]
        seen.add(start)
        component = []
        while stack:
            u = stack.pop()
            component.append(u)
            for v in adjacent[u]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
        if sum(len(adjacent[u]) for u in component) == 2 * (len(component) - 1):
            # In a tree an optimal cover may always take a leaf's neighbour.
            leaves = deque(u for u in component if len(adjacent[u]) == 1)
            while leaves:
                leaf = leaves.popleft()
                if len(adjacent[leaf]) != 1:
                    continue
                parent = next(iter(adjacent[leaf]))
                cover.add(parent)
                for u in adjacent[parent]:
                    adjacent[u].remove(parent)
                    if len(adjacent[u]) == 1:
                        leaves.append(u)
                adjacent[parent].clear()
        else:
            # Both endpoints of a maximal matching cover the whole component.
            for u in component:
                if u not in cover:
                    v = next((v for v in adjacent[u] if v not in cover), None)
                    if v is not None:
                        cover.update((u, v))
    return cover


def radius_two_tree(taxa):
    """Return a list of unit-Hamming edges on bit strings spanning the taxa."""
    taxa = sorted(set(taxa))
    if not taxa or any(len(x) != len(taxa[0]) or set(x) - {'0', '1'} for x in taxa):
        raise ValueError("supply a nonempty set of equal-length binary strings")
    width = len(taxa[0])
    words = [int(x or '0', 2) for x in taxa]
    anchor = next((b for b in words if all((x ^ b).bit_count() <= 2 for x in words)), None)
    if anchor is None:
        raise ValueError("no observed taxon lies within distance two of every taxon")
    pairs = []
    single = set()
    for x in words:
        diff = x ^ anchor
        if diff:
            lo = diff & -diff
            hi = diff ^ lo
            if hi:
                pairs.append((lo, hi))
            else:
                single.add(lo)
    chosen = approximate_cover(pairs + [(v, -v) for v in sorted(single)])
    selected = single | {v for v in chosen if v > 0}
    edges = [(0, v) for v in sorted(selected)]
    edges.extend((u if u in selected else v, u | v) for u, v in pairs)

    def decode(x):
        return format(x ^ anchor, '0{}b'.format(width)) if width else ''

    return [(decode(x), decode(y)) for x, y in edges]


if __name__ == '__main__':
    taxa = json.load(sys.stdin)
    print(json.dumps({'taxa': taxa, 'edges': radius_two_tree(taxa)}))
