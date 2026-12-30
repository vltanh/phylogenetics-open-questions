"""Exact distances on rooted networks with distinct labelled leaves."""
import argparse
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from algorithm import parse_network, scalar_sweep


def incoming(dag):
    parents = [[] for _ in dag.names]
    for v, children in enumerate(dag.children):
        for x in children:
            parents[x].append(v)
    if not parents or any(not p for p in parents[:-1]):
        raise ValueError("A network must have one root")
    for children, mark in zip(dag.children, dag.marks):
        if bool(children) != (mark is None):
            raise ValueError("Only leaves carry marks and all leaves must carry one")
    if len(dag.target_set) != dag.children.count(()):
        raise ValueError("Leaf labels must be distinct")
    return parents


def components(dag, parents):
    """Emit each nonempty component's leaf labels in its own DFS order."""
    for root, preds in enumerate(parents):
        if len(preds) != 1:
            stack = [root]
            labels = []
            while stack:
                x = stack.pop()
                if dag.marks[x] is not None:
                    labels.append(dag.marks[x])
                stack.extend(z for z in dag.children[x] if len(parents[z]) == 1)
            if labels:
                yield labels


def refine(ranks, items):
    """Map equal tuples to equal ranks across the disjoint union of the graphs."""
    seen = {}
    return [seen.setdefault((r, item), len(seen))
            for r, item in zip(ranks, items, strict=True)]


def moment_ranks(a, b):
    if a.target_set != b.target_set:
        raise ValueError("The networks must have the same leaves")
    ranks = [0] * (len(a.names) + len(b.names))
    for net in (a, b):
        for labels in components(net, incoming(net)):
            for k in range(3):
                weights = dict.fromkeys(a.target_set, 0)
                weights.update({x: j**k for j, x in enumerate(labels)})
                ranks = refine(ranks, scalar_sweep(a, weights)[0] + scalar_sweep(b, weights)[0])
    return ranks


def mu_exact(a, b):
    ranks = moment_ranks(a, b)
    left, right = Counter(ranks[:len(a.names)]), Counter(ranks[len(a.names):])
    return sum(abs(left[key] - right[key]) for key in left.keys() | right.keys())


def dominator_tree(parents):
    """Insert vertices in topological order. Binary lifting computes the parent."""
    n = len(parents)
    height = n.bit_length()
    up = [[n - 1] * height for _ in range(n)]
    depth = [0] * n
    tree = [[] for _ in range(n)]

    def meet(u, v):
        if depth[u] < depth[v]:
            u, v = v, u
        gap = depth[u] - depth[v]
        for j in range(height):
            if gap >> j & 1:
                u = up[u][j]
        if u == v:
            return u
        for j in reversed(range(height)):
            if up[u][j] != up[v][j]:
                u, v = up[u][j], up[v][j]
        return up[u][0]

    for x in reversed(range(n - 1)):
        p = parents[x][0]
        for y in parents[x][1:]:
            p = meet(p, y)
        tree[p].append(x)
        depth[x] = depth[p] + 1
        up[x][0] = p
        for j in range(1, height):
            up[x][j] = up[up[x][j - 1]][j - 1]
    return tree


def masks(children, labels, bits):
    out = []
    for cs, label in zip(children, labels, strict=True):
        value = bits.get(label, 0)
        for z in cs:
            value |= out[z]
        out.append(value)
    return out


def trip_ranks(a, b, width):
    if width < 1:
        raise ValueError("Block width must be positive")
    if a.target_set != b.target_set:
        raise ValueError("The networks must have the same leaves")
    labels = sorted(a.target_set)
    parents = (incoming(a), incoming(b))
    trees = tuple(map(dominator_tree, parents))
    ranks = [0] * (len(a.names) + len(b.names))
    for start in range(0, len(labels), width):
        bits = {x: 1 << i for i, x in enumerate(labels[start:start + width])}
        symbols = []
        for net, tree in zip((a, b), trees, strict=True):
            symbols.extend(zip(masks(net.children, net.marks, bits),
                               masks(tree, net.marks, bits), strict=True))
        ranks = refine(ranks, symbols)
    return ranks, [list(map(len, p)) for p in parents]


def trip_distances(a, b, width=64):
    if not a.edge_count or not b.edge_count:
        raise ValueError("Normalized tripartition distance requires nonempty edge sets")
    ranks, (ca, cb) = trip_ranks(a, b, width)
    left, right = ranks[:len(ca)], ranks[len(ca):]

    def missed(keys, counts, other, other_counts, allow_root):
        eligible = {key for key, c in zip(other, other_counts, strict=True) if allow_root or c}
        return Fraction(sum(c for key, c in zip(keys, counts, strict=True) if key not in eligible),
                        sum(counts))

    def distance(allow_root):
        return (missed(left, ca, right, cb, allow_root) +
                missed(right, cb, left, ca, allow_root)) / 2

    return {"edge_heads": distance(False), "all_vertices": distance(True)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--width", type=int, default=64)
    args = parser.parse_args()
    obj = json.loads(args.input.read_text())
    a, b = (parse_network(obj[key]) for key in ("first", "second"))
    result = {"mu": mu_exact(a, b)}
    if a.edge_count and b.edge_count:
        result["tripartitions"] = {k: str(v) for k, v in trip_distances(a, b, args.width).items()}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
