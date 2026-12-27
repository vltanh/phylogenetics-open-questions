"""Exact one-transfer search by conditional costs on tree edges."""

from math import inf


def indexed_tree(tree):
    """Return directed edges, root and depth-first ancestry intervals."""
    arcs, bounds, leaves = [], {}, set()
    tick = 0
    stack = [(tree, None, False)]
    while stack:
        node, parent, done = stack.pop()
        if done:
            bounds[node] = (bounds[node][0], tick)
            continue
        if isinstance(node, int):
            if node < 0 or node in leaves:
                raise ValueError("Taxa must have distinct nonnegative labels.")
            leaves.add(node)
            v = node
        elif isinstance(node, tuple) and len(node) == 2:
            v = ("internal", tick)
            stack.extend(((v, None, True), (node[1], v, False), (node[0], v, False)))
        else:
            raise ValueError("Use a nested pair or a taxon index.")
        bounds[v] = (tick, tick+1)
        tick += 1
        if parent is None:
            root = v
        else:
            arcs.append((parent, v))
    if leaves != set(range(len(leaves))):
        raise ValueError("Taxon indices must start at zero without gaps.")
    return arcs, root, bounds


def validate(columns, blocks, n):
    if any(len(c) != n or any(x not in (0, 1) for x in c) for c in columns):
        raise ValueError("Expected binary columns indexed by taxon.")
    grouped = [i for block in blocks for i in block]
    if (any(not block for block in blocks) or len(grouped) != len(columns)
            or set(grouped) != set(range(len(columns)))):
        raise ValueError("The blocks must partition all positions.")


def adjacency(arcs):
    neighbors = {}
    for u, v in arcs:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    return neighbors


def score_messages(neighbors, column):
    """Cache each oriented component on first use, without recursion."""
    values = {}

    def conditional(u, exclude):
        stack = [(u, exclude, False)]
        while stack:
            v, parent, finish = stack.pop()
            if (v, parent) in values:
                continue
            if isinstance(v, int):
                values[v, parent] = (inf, 0) if column[v] else (0, inf)
                continue
            children = [x for x in neighbors.get(v, ()) if x != parent]
            if not finish:
                stack.append((v, parent, True))
                stack.extend((w, v, False) for w in children)
                continue
            zero = one = 0
            for w in children:
                ch0, ch1 = values[w, v]
                zero += min(ch0, ch1 + 1)
                one += min(ch0 + 1, ch1)
            values[v, parent] = zero, one
        return values[u, exclude]

    return conditional


def candidate_scores(tree, columns, blocks, require_coeval_parents=True):
    """Yield (candidate, total) for the baseline and all legal directed pairs.

    The rooted tuple tree uses consecutive integer taxa from zero. Columns
    are indexed by taxon. Each block lists its positions in the alignment.
    The default requires a reduced network and coeval reticulation parents.
    False uses the strict vertical clock alone, which allows an optional
    passive spacer on the recipient branch under the dual-clock convention.
    """
    arcs, root, bounds = indexed_tree(tree)
    validate(columns, blocks, (len(arcs) + 2) // 2)
    baseline = [min(score_messages(adjacency(arcs), c)(root, None)) for c in columns]

    def ancestor(u, v):
        start, stop = bounds[u]
        return start <= bounds[v][0] < stop

    def choose_switching(scores):
        return sum(min(sum(baseline[i] for i in block), sum(scores[i] for i in block))
                   for block in blocks)

    yield None, sum(baseline)
    for p, r in arcs:
        moved, kept = [], []
        allowed = {}
        for u, v in arcs:
            if ancestor(r, v):
                if v != r:
                    moved.append((u, v))
            else:
                kept.append((u, v))
                if not ancestor(v, r) and (
                    not require_coeval_parents or not ancestor(p, v)
                ):
                    allowed[(u, v)] = []
        moved_neighbors, kept_neighbors = adjacency(moved), adjacency(kept)
        for column in columns:
            conditional = score_messages(kept_neighbors, column)
            moved_root = score_messages(moved_neighbors, column)(r, None)
            for (u, v), scores in allowed.items():
                components = conditional(u, v), conditional(v, u), moved_root
                zero = sum(min(m0, m1 + 1) for m0, m1 in components)
                one = sum(min(m0 + 1, m1) for m0, m1 in components)
                scores.append(min(zero, one))
        for donor, scores in allowed.items():
            yield (donor, (p, r)), choose_switching(scores)
