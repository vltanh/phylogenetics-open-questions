"""Exhaustive template search with local BUILD. Taxa have distinct nonnegative integer labels."""

from itertools import combinations, combinations_with_replacement, product


def build(symbols, triples):
    if not symbols:
        return None
    if len(symbols) == 1:
        return next(iter(symbols))
    adj = {v: set() for v in symbols}
    for a, b, c in triples:
        if {a, b, c} <= symbols:
            adj[a].add(b)
            adj[b].add(a)
    groups = []
    remaining = set(symbols)
    while remaining:
        todo = [remaining.pop()]
        found = set(todo)
        while todo:
            others = adj[todo.pop()] & remaining
            todo.extend(others)
            remaining.difference_update(others)
            found.update(others)
        groups.append(found)
    if len(groups) == 1:
        return None
    trees = [build(g, triples) for g in groups]
    if None in trees:
        return None
    result = trees[0]
    for t in trees[1:]:
        result = (result, t)
    return result


def assemble(taxa, local, slots):
    """Connect the component stems through distinct slot vertices, then suppress unary vertices."""
    first = max(taxa) + 1 + 2 * len(slots)
    stems = list(range(first, first + len(local)))
    nxt = first + len(local)
    arcs = set()

    def add(t):
        nonlocal nxt
        if isinstance(t, int):
            return t
        u = nxt
        nxt += 1
        arcs.update(((u, add(t[0])), (u, add(t[1]))))
        return u

    for stem, tree in zip(stems, local, strict=True):
        arcs.add((stem, add(tree)))
    for stem, pair in zip(stems[1:], slots, strict=True):
        arcs.update((slot, stem) for slot in pair)

    root = stems[0]
    while True:
        vertices = set(taxa) | {root} | {v for e in arcs for v in e}
        for v in sorted(vertices - taxa):
            ins = [a for a, b in arcs if b == v]
            outs = [b for a, b in arcs if a == v]
            if len(outs) != 1 or len(ins) > 1:
                continue
            arcs.difference_update([(v, outs[0]), *((u, v) for u in ins)])
            if ins:
                arcs.add((ins[0], outs[0]))
            else:
                root = outs[0]
            break
        else:
            return root, vertices, arcs


def laminar(a, b):
    return a.isdisjoint(b) or a <= b or b <= a


def undominated(profile):
    return {p for p in profile if not any(p < other for other in profile)}


def reduce_anchors(taxa, profile, k):
    """Return equivalent rows, None for certified infeasibility."""
    anchors = {p for p in profile if len(p) == max(0, len(taxa) - 2)}
    remaining = {p for p in profile if not any(p <= a for a in anchors)}
    cap = 2**k
    if len(anchors) > cap:
        return None
    if len(anchors) < cap - 1:
        return undominated(profile)
    family = frozenset().union(*remaining)
    if not all(laminar(a, b) for a, b in combinations(family, 2)):
        return None
    return anchors | {family}


def projections(tree, home, parents, slots):
    rows = set()
    for choice in product((0, 1), repeat=len(parents)):
        blocks = [{v: frozenset((v,)) for v in group} for group in home]
        regions = [frozenset(group) for group in home]
        for j in range(len(parents), 0, -1):
            if regions[j]:
                side = choice[j - 1]
                donor = parents[j - 1][side]
                blocks[donor][slots[j - 1][side]] = regions[j]
                regions[donor] |= regions[j]
        if any(not laminar(c, b) for c in tree for b in regions):
            continue
        local = []
        for b, parts in zip(regions, blocks):
            triples = set()
            for c in tree:
                if not c <= b or any(c < d for d in parts.values()):
                    continue
                inside = {v for v, d in parts.items() if d <= c}
                for x, y in combinations(sorted(inside), 2):
                    triples.update((x, y, z) for z in parts.keys() - inside)
            local.append(frozenset(triples))
        rows.add(tuple(local))
    return rows


def solve(taxa, profile, k):
    """Return a minimum-rank network under budget k. Homes and switchings are enumerated."""
    taxa = frozenset(taxa)
    profile = frozenset(frozenset(frozenset(c) for c in t) for t in profile)
    if any(type(v) is not int or v < 0 for v in taxa):
        raise ValueError("taxa must be nonnegative integers")
    if not taxa or not profile or type(k) is not int or k < 0:
        raise ValueError("require nonempty taxa and profile and nonnegative budget")
    if any(
        not 1 < len(c) < len(taxa)
        or not c <= taxa
        or any(type(v) is not int for v in c)
        for t in profile
        for c in t
    ):
        raise ValueError("only proper nonsingleton input clusters are allowed")
    if any(not laminar(a, b) for t in profile for a, b in combinations(t, 2)):
        raise ValueError("every input hierarchy must be laminar")
    profile = undominated(profile)
    for r in range(k + 1):
        slots = [(max(taxa) + 1 + 2 * j, max(taxa) + 2 + 2 * j) for j in range(r)]
        donor_pairs = [
            list(combinations_with_replacement(range(j), 2)) for j in range(1, r + 1)
        ]
        for parents in product(*donor_pairs):
            donors = [set() for _ in range(r + 1)]
            for pair, markers in zip(parents, slots):
                for u, s in zip(pair, markers):
                    donors[u].add(s)
            for homes in product(range(r + 1), repeat=len(taxa)):
                home = [set() for _ in range(r + 1)]
                for x, c in zip(sorted(taxa), homes):
                    home[c].add(x)
                symbols = [a | b for a, b in zip(home, donors)]
                if not all(symbols):
                    continue
                options = [projections(t, home, parents, slots) for t in profile]
                for assignments in product(*options):
                    local = [
                        build(s, set().union(*ts))
                        for s, ts in zip(symbols, zip(*assignments))
                    ]
                    if None not in local:
                        return assemble(taxa, local, slots)
    return None
