"""Count perfect unrooted binary topologies and return one rooted at taxon 0.

A successful witness is a nested pair on taxa 1,...,n-1. Attach the leaf
0 above its root. Columns are complete sequences of length n, with hashable states.
"""
from collections import Counter, defaultdict
from itertools import combinations


def hierarchy(n, columns):
    all_taxa = frozenset(range(1, n))
    clusters = {all_taxa, *(frozenset([i]) for i in all_taxa)}
    for c in columns:
        if len(set(c)) != 2:
            continue
        block = frozenset(i for i in all_taxa if c[i] != c[0])
        if block in clusters:
            continue
        if any(block & h and not (block <= h or h <= block) for h in clusters):
            return None
        clusters.add(block)
    children = defaultdict(list)
    # Construct inclusion covers by inserting each taxon along its sorted chain.
    # Each valid family has O(n) sets. Counting cardinalities supplies the order.
    by_size = sorted(clusters, key=len)
    edges = set()
    for i in all_taxa:
        chain = [s for s in by_size if i in s]
        edges.update(zip(chain, chain[1:]))
    for child, parent in edges:
        children[parent].append(child)
    for cc in children.values():
        cc.sort(key=min)
    return all_taxa, children


def solve_vertex(q, quartets):
    # The parent port is q-1. A mask is the descendant set in the rooted local tree.
    top = (1 << (q - 1)) - 1
    count, witness = {}, {}
    for mask in range(1, top + 1):
        if any(mask & a and mask & a != a and mask & b and mask & b != b
               for a, b in quartets):
            count[mask] = 0
            continue
        if mask & (mask - 1) == 0:
            count[mask] = 1
            witness[mask] = mask.bit_length() - 1
            continue
        left = (mask - 1) & mask
        total = 0
        while left:
            right = mask ^ left
            if left < right and count[left] and count[right]:
                total += count[left] * count[right]
                if mask not in witness:
                    witness[mask] = witness[left], witness[right]
            left = (left - 1) & mask
        count[mask] = total
    return count[top], witness.get(top)


def plug(tree, replacements):
    if isinstance(tree, int):
        return replacements[tree]
    return tuple(plug(branch, replacements) for branch in tree)


def perfect(n, columns):
    if n < 3 or any(len(c) != n for c in columns):
        raise ValueError("expected at least three taxa and complete columns")
    h = hierarchy(n, columns)
    if h is None:
        return 0, None
    full, children = h
    rules = {h: set() for h in children}
    for c in columns:
        totals = Counter(c)
        side = {}
        for group in [full, *(g for cc in children.values() for g in cc)]:
            inside = Counter(c[i] for i in group)
            crossing = [s for s, m in inside.items() if m < totals[s]]
            if len(crossing) > 1:
                return 0, None
            side[group] = crossing   # empty or a singleton
        for h, cc in children.items():
            by_state = defaultdict(list)
            for i, group in enumerate([*cc, h]):
                for state in side[group]:
                    by_state[state].append(i)
            fans = [[(1 << ports[0]) | (1 << i) for i in ports[1:]]
                    for ports in by_state.values()]
            for first, second in combinations(fans, 2):
                for a in first:
                    for b in second:
                        rules[h].add(tuple(sorted((a, b))))
    count = 1
    subtrees = {frozenset([i]): i for i in full}
    for h in sorted(children, key=len):
        cc = children[h]
        local_count, local_tree = solve_vertex(len(cc) + 1, rules[h])
        if local_count == 0:
            return 0, None
        count *= local_count
        subtrees[h] = plug(local_tree, [subtrees[g] for g in cc])
    return count, subtrees[full]


if __name__ == "__main__":
    import json
    import sys

    data = json.load(sys.stdin)
    count, tree = perfect(data["n"], data["columns"])
    print(json.dumps({"count": count, "tree_with_outgroup_0": tree}))
