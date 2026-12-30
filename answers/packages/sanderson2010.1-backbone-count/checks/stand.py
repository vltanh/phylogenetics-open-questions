"""Count binary unrooted supertrees and the trees displaying each split.

JSON fields: n, anchor, backbone, splits. Labels are integers 0,...,n-1.
The backbone is a nested pair whose root was adjacent to the anchor.
For deep trees, pass {"postorder": [...]} with integer leaves and null joins.
Each additional partial split is given by its two nonempty lists of taxa.
"""
import argparse
import json


def bits(labels):
    mask = 0
    for x in labels:
        mask |= 1 << x
    return mask


def subsets(mask):
    part = mask
    while True:
        yield part
        if part == 0:
            return
        part = (part - 1) & mask


def count_stand(n, anchor, backbone, splits):
    if n < 3 or anchor not in range(n):
        raise ValueError("invalid leaf count or anchor")
    full = (1 << n) - 1
    children = {0: None}

    # A flat postorder representation also avoids a JSON parser's nesting limit.
    pending = [backbone]
    if isinstance(backbone, dict):
        pending = list(reversed(backbone["postorder"]))
    stack = []
    while pending:
        node = pending.pop()
        if type(node) is int:
            if node not in range(n) or node == anchor:
                raise ValueError("invalid backbone label")
            core = 1 << node
            children[core] = None
        elif node is None:
            if len(stack) < 2:
                raise ValueError("a backbone join requires two children")
            right, left = stack.pop(), stack.pop()
            if left & right:
                raise ValueError("repeated backbone leaf")
            core = left | right
            children[core] = (left, right)
        elif isinstance(node, (list, tuple)) and len(node) == 2:
            left, right = node
            pending.extend([None, right, left])
            continue
        else:
            raise ValueError("expected a leaf label or binary backbone node")
        stack.append(core)
    if len(stack) != 1:
        raise ValueError("backbone must form one tree")
    core_root = stack[0]
    if core_root.bit_count() < 2:
        raise ValueError("backbone needs at least three leaves including anchor")
    extras = full ^ core_root ^ (1 << anchor)
    partials = []
    for left, right in splits:
        if any(x not in range(n) for x in [*left, *right]):
            raise ValueError("label outside the taxon set")
        a, b = bits(left), bits(right)
        if not a or not b or a & b:
            raise ValueError("partial split must have disjoint nonempty sides")
        partials.append((a, b))

    def divisions(core, extra):
        # Empty core on both sides: put the least present taxon on the left.
        if core == 0:
            for side in subsets(extra):
                if side != extra and side & (extra & -extra):
                    yield (0, side), (0, extra ^ side)
            return
        for side in subsets(extra):
            if side:
                yield (0, side), (core, extra ^ side)
            if children[core] is not None:
                a, b = children[core]
                yield (a, side), (b, extra ^ side)

    counts = {}
    ascending = list(reversed(list(subsets(extras))))
    for core in children:  # backbone is stored in postorder
        for extra in ascending:
            cluster = core | extra
            if not cluster:
                continue
            if any(cluster & a and cluster & b and (~cluster) & a and (~cluster) & b
                   for a, b in partials):
                count = 0
            elif cluster.bit_count() == 1:
                count = 1
            else:
                count = sum(counts[u] * counts[v] for u, v in divisions(core, extra))
            counts[core, extra] = count

    root = (core_root, extras)
    outside = {root: 1}
    frequencies = {}
    for state in reversed(counts):
        multiplier = outside.get(state, 0)
        if multiplier == 0 or counts[state] == 0:
            continue
        core, extra = state
        cluster = core | extra
        frequencies[cluster] = multiplier * counts[state]
        if cluster.bit_count() == 1:
            continue
        for u, v in divisions(core, extra):
            if counts[u] and counts[v]:
                outside[u] = outside.get(u, 0) + multiplier * counts[v]
                outside[v] = outside.get(v, 0) + multiplier * counts[u]
    return counts[root], frequencies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile")
    args = parser.parse_args()
    with open(args.profile) as stream:
        profile = json.load(stream)
    size, counts = count_stand(**profile)
    print(json.dumps({"stand_size": size, "split_counts": [
        {"away_from_anchor": [i for i in range(profile["n"]) if (mask >> i) & 1],
         "trees": count} for mask, count in sorted(counts.items())]}, indent=2))
