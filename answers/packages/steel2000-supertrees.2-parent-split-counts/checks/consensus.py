"""Exact strict and majority consensus over unrooted parent trees.

Give a JSON list of source trees on stdin. A leaf is a string. A list at the
outermost level gives the neighbors of an unrooted internal node (degree at
least three); every other list groups at least two branches. One- and two-leaf
sources may be given as a string or a pair. Use --binary for binary parents.
"""
from collections import defaultdict
from itertools import combinations
import argparse
import json
import sys


def source_parts(tree, index):
    """Return the taxon set, edge splits (one side), and vertex partitions."""
    edges, vertices, seen = [], [], set()

    def visit(node, top):
        if isinstance(node, str):
            if node in seen:
                raise ValueError(f"duplicate source leaf {node!r}")
            seen.add(node)
            return 1 << index[node]
        if not isinstance(node, list) or len(node) < 2:
            raise ValueError("expected a leaf name or a list of at least two branches")
        parts = [visit(child, False) for child in node]
        union = sum(parts)
        edges.extend(parts)
        vertices.append((parts, union, top))
        return union

    universe = visit(tree, True)
    if isinstance(tree, list) and len(tree) == 2 and universe.bit_count() > 2:
        raise ValueError("represent an unrooted tree at a vertex of degree at least three")
    stars = [tuple(parts if top else [*parts, universe ^ own])
             for parts, own, top in vertices if not top or len(parts) >= 3]
    return universe, set(edges), stars


def names(node):
    if isinstance(node, str):
        yield node
    elif isinstance(node, list) and len(node) >= 2:
        for child in node:
            yield from names(child)
    else:
        raise ValueError("invalid source tree")


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def local_tables(trees, index):
    """Partitions of each scope realizable at a parent vertex."""
    tables = []

    def binary(scope, edges, stars):
        patterns = {(scope,)}
        patterns.update(tuple(sorted((a, scope ^ a))) for a in edges if a and a != scope)
        patterns.update(tuple(sorted(star)) for star in stars)
        tables.append((scope, patterns))

    covered = 0
    for tree in trees:
        scope, edges, vertices = source_parts(tree, index)
        if all(len(v) <= 3 for v in vertices):
            binary(scope, edges, vertices)
            covered |= scope
            continue
        # Display of a soft polytomy is determined by its resolved quartets.
        internal = [e for e in edges if min(e.bit_count(), (scope ^ e).bit_count()) >= 2]
        if not internal:
            continue
        for quad in combinations(bits(scope), 4):
            quartet = sum(quad)
            side = next((e & quartet for e in internal if (e & quartet).bit_count() == 2), 0)
            if side:
                other = quartet ^ side
                binary(quartet, [*quad, side],
                       [(*bits(side), other), (*bits(other), side)])
                covered |= quartet
    for bit in bits(((1 << len(index)) - 1) ^ covered):
        binary(bit, [], [])
    return tables


def joined_arcs(tables, n, binary):
    """Join local partitions using canonical colors and a common taxon order."""
    lookup = [[] for _ in range(n)]
    state = []
    for scope, patterns in tables:
        positions = [b.bit_length() - 1 for b in bits(scope)]
        root = {}
        for parts in patterns:
            node, at = root, {}
            for pos in positions:
                group = next(i for i, mask in enumerate(parts) if mask & (1 << pos))
                color = at.setdefault(group, len(at))
                node = node.setdefault(color, {})
        local = len(state)
        state.append([root, {}])
        for j in positions:
            lookup[j].append(local)

    arcs = defaultdict(list)
    prefix_count = 0
    masks = []

    def visit(pos):
        nonlocal prefix_count
        prefix_count += 1
        if pos == n:
            if len(masks) >= 3:
                children = tuple(masks[1:])
                arcs[sum(children)].append(children)
            return
        cap = len(masks) + 1
        if binary:
            cap = min(cap, 3)
        for color in range(cap):
            undo = []
            inserted = color == len(masks)
            for local in lookup[pos]:
                node, mapping = state[local]
                new = color not in mapping
                c = len(mapping) if new else mapping[color]
                if c not in node:
                    break
                undo.append((local, node, new))
                if new:
                    mapping[color] = c
                state[local][0] = node[c]
            else:
                if inserted:
                    masks.append(0)
                masks[color] |= 1 << pos
                visit(pos + 1)
                masks[color] ^= 1 << pos
                if inserted:
                    masks.pop()
            for local, node, new in reversed(undo):
                state[local][0] = node
                if new:
                    del state[local][1][color]

    visit(0)
    return arcs, prefix_count


def parent_counts(trees, binary=False):
    taxa = sorted({x for tree in trees for x in names(tree)})
    n = len(taxa)
    if n == 0:
        raise ValueError("at least one taxon is required")
    index = {name: i for i, name in enumerate(taxa)}
    tables = local_tables(trees, index)
    if n <= 2:
        return taxa, 1, {}, {"prefixes": 0, "arcs": 0}
    arcs, prefixes = joined_arcs(tables, n, binary)
    root = (1 << n) - 2
    order = sorted(arcs, key=int.bit_count)
    inside = {1 << i: 1 for i in range(1, n)}
    for parent in order:
        weight = 0
        for children in arcs[parent]:
            product = 1
            for child in children:
                product *= inside.get(child, 0)
            weight += product
        inside[parent] = weight
    outside = defaultdict(int, {root: 1})
    for parent in reversed(order):
        if not outside[parent]:
            continue
        for children in arcs[parent]:
            left = [outside[parent]]
            for child in children:
                left.append(left[-1] * inside.get(child, 0))
            right = 1
            for i in reversed(range(len(children))):
                child = children[i]
                outside[child] += left[i] * right
                right *= inside.get(child, 0)
    support = {s: v * outside[s] for s, v in inside.items()
               if 1 < s.bit_count() < n-1 and v * outside[s]}
    return taxa, inside.get(root, 0), support, {"prefixes": prefixes,
                                               "arcs": sum(map(len, arcs.values()))}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--binary", action="store_true", help="count only fully resolved parents")
    args = ap.parse_args()
    taxa, total, support, work = parent_counts(json.load(sys.stdin), args.binary)

    def side(mask):
        return [taxa[i] for i in range(len(taxa)) if mask >> i & 1]

    print(json.dumps({"taxa": taxa, "parent_count": total, "work": work,
                      "split_counts": [{"side": side(s), "count": k} for s, k in sorted(support.items())],
                      "strict": [side(s) for s, k in sorted(support.items()) if k == total],
                      "majority": [side(s) for s, k in sorted(support.items()) if 2*k > total]},
                     indent=2))


if __name__ == "__main__":
    main()
