"""Exact color-and-complete MinRS, with a flat-block chromatic shortcut."""

from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import json


def graph(vertices, edges):
    neighbors = {v: set() for v in vertices}
    for x, y in edges:
        neighbors[x].add(y)
        neighbors[y].add(x)
    return neighbors


def components(vertices, edges):
    adjacency = graph(vertices, edges)
    unseen = set(adjacency)
    parts = []
    while unseen:
        root = min(unseen)
        unseen.remove(root)
        frontier = [root]
        part = [root]
        while frontier:
            children = unseen & adjacency[frontier.pop()]
            unseen.difference_update(children)
            frontier.extend(children)
            part.extend(children)
        parts.append(frozenset(part))
    return parts


def chromatic(G):
    """Count independent-set covers by inclusion–exclusion."""
    vertices = sorted(G)
    n = len(vertices)
    if n == 0:
        return 0
    positions = {v: 1 << i for i, v in enumerate(vertices)}
    closed = [positions[v] | sum(positions[w] for w in G[v]) for v in vertices]
    I = [1] * (1 << n)
    for mask in range(1, 1 << n):
        bit = mask & -mask
        I[mask] = I[mask ^ bit] + I[mask & ~closed[bit.bit_length() - 1]]
    signs = [(-1 if (n - mask.bit_count()) % 2 else 1) for mask in range(1 << n)]
    lo, hi = 1, n
    while lo < hi:
        mid = (lo + hi) // 2
        if sum(sign * ways ** mid for sign, ways in zip(signs, I, strict=True)) > 0:
            hi = mid
        else:
            lo = mid + 1
    return lo


def optimal_coloring(G):
    """Recover cells by edge addition or nonedge contraction."""
    G = {v: set(neighbors) for v, neighbors in G.items()}
    parts = {v: {v} for v in G}
    k = chromatic(G)
    while True:
        pair = next(((x, y) for x, y in combinations(sorted(G), 2) if y not in G[x]), None)
        if pair is None:
            return tuple(frozenset(parts[v]) for v in sorted(parts))
        x, y = pair
        contracted = {v: neighbors - {y} for v, neighbors in G.items() if v != y}
        for v in G[y]:
            contracted[v].add(x)
            contracted[x].add(v)
        if chromatic(contracted) == k:
            parts[x].update(parts.pop(y))
            G = contracted
        else:
            G[x].add(y)
            G[y].add(x)


def root_graphs(taxa, triplets):
    blocks = components(taxa, ((x, y) for x, y, _ in triplets))
    which = {leaf: i for i, block in enumerate(blocks) for leaf in block}
    nonsingletons = [i for i, block in enumerate(blocks) if len(block) > 1]
    witnesses = defaultdict(list)
    flat = True
    for x, y, z in triplets:
        i, j = which[x], which[z]
        if i == j:
            flat = False
        elif len(blocks[j]) > 1:
            witnesses[i, j].append((x, y))
    forced = [edge for edge, pairs in witnesses.items()
              if len(components(blocks[edge[0]], pairs)) == 1]
    return blocks, graph(nonsingletons, witnesses), graph(nonsingletons, forced), flat


def pair_requirements(triplets):
    outgroups = defaultdict(set)
    for x, y, z in triplets:
        outgroups[x, y].add(z)
    pairs = sorted(outgroups)
    leaf_to_pairs = defaultdict(set)
    for index, pair in enumerate(pairs):
        for leaf in pair:
            leaf_to_pairs[leaf].add(index)
    edges = [(i, j) for i, pair in enumerate(pairs)
             for z in outgroups[pair] for j in leaf_to_pairs[z]]
    return [(frozenset(pair), frozenset(outgroups[pair])) for pair in pairs], graph(range(len(pairs)), edges)


def combine(requirements, colors):
    return [(frozenset().union(*(requirements[i][0] for i in indices)),
             frozenset().union(*(requirements[i][1] for i in indices))) for indices in colors]


def complete(taxa, requirements):
    """Find compatible witness clusters for positive/negative sets or return None."""
    if any(positive & negative for positive, negative in requirements):
        return None
    witnesses = set()
    agenda = [(taxa, requirements)]
    while agenda:
        leaves, requests = agenda.pop()
        active = []
        edges = []
        for positive, negative in requests:
            if not negative:
                witnesses.add(leaves)
            else:
                active.append((positive, negative))
                anchor = min(positive)
                edges.extend((anchor, leaf) for leaf in positive if leaf != anchor)
        if not active:
            continue
        parts = components(leaves, edges)
        if len(parts) == 1:
            return None
        owner = {leaf: i for i, part in enumerate(parts) for leaf in part}
        groups = [[] for _ in parts]
        for positive, negative in active:
            i = owner[min(positive)]
            groups[i].append((positive, negative & parts[i]))
        agenda.extend((part, group) for part, group in zip(parts, groups, strict=True) if group)
    return witnesses


def tree_from_clusters(taxa, clusters):
    family = {frozenset([leaf]) for leaf in taxa} | {taxa} | set(clusters)
    children = defaultdict(list)
    for cluster in family - {taxa}:
        parent = min((parent for parent in family if cluster < parent), key=len)
        children[parent].append(cluster)

    def tree(cluster):
        if len(cluster) == 1:
            return next(iter(cluster))
        return tuple(tree(child) for child in sorted(children[cluster], key=min))

    return tree(taxa)


def complete_coloring(taxa, requirements, G, limit):
    """Search proper colorings, rejecting an uncompletable partial coloring."""
    order = sorted(G, key=lambda v: (-len(G[v]), v))
    colors = []

    def visit(i):
        if i == len(order):
            return complete(taxa, combine(requirements, colors))
        vertex = order[i]
        for j in range(min(len(colors) + 1, limit)):
            if j == len(colors):
                colors.append({vertex})
                witness = visit(i + 1)
                colors.pop()
            elif not G[vertex] & colors[j]:
                colors[j].add(vertex)
                if complete(taxa, combine(requirements, colors)) is None:
                    witness = None
                else:
                    witness = visit(i + 1)
                colors[j].remove(vertex)
            else:
                continue
            if witness is not None:
                return witness
        return None

    return visit(0)


def solve(n, triplets):
    taxa = frozenset(range(n))
    if n == 1:
        return {"optimum": 0, "tree": 0, "method": "single_leaf"}
    blocks, strong, weak, flat = root_graphs(taxa, triplets)
    root_lower = chromatic(weak)
    incumbent = None
    if flat:
        colors = optimal_coloring(strong)
        incumbent = {frozenset().union(*(blocks[i] for i in color)) for color in colors}
        if len(incumbent) == root_lower:
            return {"optimum": 1 + root_lower, "tree": tree_from_clusters(taxa, incumbent),
                    "method": "root_chromatic_certificate"}

    requests, G = pair_requirements(triplets)
    if incumbent is None:
        incumbent = complete(taxa, requests)
        if incumbent is None:
            return {"optimum": None, "tree": None, "method": "inconsistent_triplets"}

    lower = max(root_lower, chromatic(G))
    for k in range(lower, len(incumbent)):
        candidate = complete_coloring(taxa, requests, G, k)
        if candidate is not None:
            return {"optimum": len(candidate) + 1,
                    "tree": tree_from_clusters(taxa, candidate), "method": "color_and_complete"}
    return {"optimum": len(incumbent) + 1,
            "tree": tree_from_clusters(taxa, incumbent), "method": "matching_lower_bound"}


def run(data):
    n = data["leaves"]
    if type(n) is not int or n < 1:
        raise ValueError("need a positive leaf count")
    triplets = set()
    for x, y, z in data["triplets"]:
        if any(type(v) is not int or not 0 <= v < n for v in (x, y, z)) or len({x, y, z}) != 3:
            raise ValueError("triplet coordinates must be three distinct leaves")
        triplets.add((min(x, y), max(x, y), z))
    return solve(n, sorted(triplets))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    args = parser.parse_args()
    print(json.dumps(run(json.loads(args.data.read_text())), indent=2))
