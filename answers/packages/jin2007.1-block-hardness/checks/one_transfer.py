"""Exact one-transfer search by conditional score messages on tree edges."""

from functools import cache


def indexed_tree(tree):
    """Return topology as directed arcs, root and ancestry intervals."""
    arcs, bounds = [], {}
    tick = 0

    def traverse(node):
        nonlocal tick
        start = tick
        tick += 1
        vertex = node if isinstance(node, int) else ("internal", start)
        if isinstance(node, tuple):
            arcs.extend((vertex, traverse(child)) for child in node)
        bounds[vertex] = (start, tick)
        return vertex

    root = traverse(tree)
    return arcs, root, bounds


def adjacency(arcs):
    neighbors = {}
    for u, v in arcs:
        neighbors.setdefault(u, []).append(v)
        neighbors.setdefault(v, []).append(u)
    return neighbors


def score_messages(neighbors, column, infinity):
    @cache
    def conditional(u, exclude):
        if isinstance(u, int):
            return (0, infinity) if not column[u] else (infinity, 0)
        zero = one = 0
        for child in neighbors.get(u, ()):
            if child == exclude:
                continue
            child_zero, child_one = conditional(child, u)
            zero += min(child_zero, child_one + 1)
            one += min(child_zero + 1, child_one)
        return zero, one

    return conditional


def candidate_scores(tree, columns, blocks, require_coeval_parents=True):
    """Return the baseline and all legal one-transfer scores.

    Taxa in the rooted tuple tree are numbered from zero. Columns are
    indexed by taxon, and blocks lists disjoint ranges of column indices.
    A candidate is keyed by its directed donor and recipient edges.
    """
    arcs, root, bounds = indexed_tree(tree)
    infinity = len(arcs) + 2
    neighbors = adjacency(arcs)
    baseline = [
        min(score_messages(neighbors, column, infinity)(root, None))
        for column in columns
    ]

    def ancestor(u, v):
        start, stop = bounds[u]
        return start <= bounds[v][0] < stop

    def choose_switching(scores):
        return sum(
            min(sum(baseline[i] for i in block), sum(scores[i] for i in block))
            for block in blocks
        )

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
            conditional = score_messages(kept_neighbors, column, infinity)
            moved_root = score_messages(moved_neighbors, column, infinity)(r, None)
            for (u, v), scores in allowed.items():
                components = conditional(u, v), conditional(v, u), moved_root
                zero = sum(min(m0, m1 + 1) for m0, m1 in components)
                one = sum(min(m0 + 1, m1) for m0, m1 in components)
                scores.append(min(zero, one))
        for donor, scores in allowed.items():
            yield (donor, (p, r)), choose_switching(scores)
