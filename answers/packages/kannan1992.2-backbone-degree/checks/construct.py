"""Perfect phylogeny by legal-cut preservation and proper clusters."""
from itertools import chain, combinations


def groups(column):
    index = {}
    for i, state in enumerate(column):
        index.setdefault(state, []).append(i)
    return tuple(tuple(indices) for indices in index.values())


def components(n, blocks):
    """Connected components of the union of stars on the given blocks."""
    adj = [[] for _ in range(n)]
    for block in blocks:
        first, *rest = block
        for other in rest:
            adj[first].append(other)
            adj[other].append(first)
    seen = set()
    for start in range(n):
        if start in seen:
            continue
        seen.add(start)
        stack, block = [start], [start]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:
                    stack.append(v)
                    block.append(v)
                    seen.add(v)
        yield tuple(block)


def crosses(block, side):
    first = block[0] in side
    return any((i in side) != first for i in block)


def legal(profile, side):
    return all(sum(crosses(group, side) for group in col) <= 1 for col in profile)


def patterns(profile, which):
    """Retain one column per pair of stars' edges on the current cells."""
    witnesses = {}
    for j, column in enumerate(profile):
        fans = []
        for group in column:
            cells = sorted({which[x] for x in group})
            if len(cells) > 1:
                fans.append([(cells[0], other) for other in cells[1:]])
        for first, second in combinations(fans, 2):
            for a in first:
                for b in second:
                    witnesses.setdefault((a, b), j)
    return set(witnesses.values())


def compress(n, columns):
    """Return column indices preserving every legal split, including trivial cuts."""
    if n < 1 or any(len(col) != n for col in columns):
        raise ValueError("expected complete columns over a nonempty set of taxa")
    profile = tuple(map(groups, columns))
    r = max(map(len, profile), default=1)
    chosen = set()
    stack = [tuple((i,) for i in range(n))]
    while stack:
        blocks = stack.pop()
        which = [None] * n
        for i, block in enumerate(blocks):
            for x in block:
                which[x] = i
        for j, col in enumerate(profile):
            if sum(any(which[x] != which[group[0]] for x in group) for group in col) > 1:
                break
        else:
            continue
        if len(blocks) <= r:
            if r**4 <= 1 << r:
                chosen.update(patterns(profile, which))
                continue
            # The last block stays outside. Complementing preserves legality.
            for mask in range(1, 1 << (len(blocks) - 1)):
                side = {x for i, block in enumerate(blocks) if mask >> i & 1 for x in block}
                for t, column in enumerate(profile):
                    if not legal((column,), side):
                        chosen.add(t)
                        break
            continue
        chosen.add(j)
        # One child per possible split state, including the unsplit case in each.
        for a in range(len(col)):
            equal = (g for i, g in enumerate(col) if i != a)
            subblocks = tuple(components(n, chain(blocks, equal)))
            assert len(subblocks) < len(blocks)
            stack.append(subblocks)
    return tuple(i for i in range(len(columns)) if i in chosen)


def proper_clusters(n, profile):
    """All proper candidates avoiding taxon zero, with trivial clusters included."""
    away = frozenset(range(1, n))
    clusters = {away} | {frozenset([x]) for x in away}
    for column in profile:
        # The first group contains taxon zero.
        old = [frozenset()]
        for group in column[1:]:
            fresh = [v.union(group) for v in old]
            old.extend(fresh)
            clusters.update(fresh)
    return sorted(clusters, key=len)


def forest(n, profile, side):
    """Compress the equalities for the defined coordinates of the splitting vector."""
    equal = []
    for col in profile:
        split = [i for i, g in enumerate(col) if crosses(g, side)]
        if len(split) > 1:
            return None
        if split:
            equal.extend(g for i, g in enumerate(col) if i != split[0])
    return tuple(components(n, equal))


def combine(trees):
    """Pair adjacent subtrees in rounds. Every union here is legal."""
    while len(trees) > 1:
        trees = [(trees[i], trees[i+1]) if i+1 < len(trees) else trees[i]
                 for i in range(0, len(trees), 2)]
    return trees[0]


def construct(n, columns):
    """Return a binary witness rooted next to taxon zero, or None on failure."""
    if n < 3:
        raise ValueError("expected at least three taxa")
    kept = compress(n, columns)
    profile = tuple(groups(columns[i]) for i in kept)
    table, good = {}, {}
    for side in proper_clusters(n, profile):
        pi = forest(n, profile, side)
        if pi is None:
            continue
        table[side] = pi
        if len(side) == 1:
            good[side] = next(iter(side))
            continue
        for child, left in good.items():
            if not child < side or any(crosses(b, child) for b in pi):
                continue
            rest = side - child
            if rest in table:
                if rest not in good:
                    continue
                right = good[rest]
            else:
                parts = [frozenset(b) for b in components(n, chain(pi, table[child]))
                         if b[0] in rest]
                assert frozenset().union(*parts) == rest
                if not all(b in good for b in parts):
                    continue
                right = combine([good[b] for b in parts])
            break
        else:
            continue
        good[side] = left, right
    return good.get(frozenset(range(1, n)))


if __name__ == "__main__":
    import json
    import sys
    data = json.load(sys.stdin)
    print(json.dumps(construct(data["n"], data["columns"])))
