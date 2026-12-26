"""Recover a positive binary topology from exact or bounded-error distances."""

from itertools import combinations


def pair(a, b):
    return (a, b) if a < b else (b, a)


def quartet_partner(x, a, b, c, distances, eta):
    """Return the leaf paired with x using two available complementary sums."""
    partitions = ((a, b, c), (b, a, c), (c, a, b))
    scored = []
    for partner, other, last in partitions:
        left = distances.get(pair(x, partner))
        right = distances.get(pair(other, last))
        if left is not None and right is not None:
            scored.append((partner, left + right))
    if len(scored) < 2:
        raise ValueError("fewer than two pair sums are available")
    (first, score_first), (second, score_second) = scored[:2]
    difference = score_first - score_second
    if abs(difference) <= 4 * eta:
        return next(partner for partner, _, _ in partitions if partner not in (first, second))
    return first if difference < 0 else second


def directed_representatives(tree, leaf_count):
    """For every directed edge choose a leaf on the destination side."""
    root = leaf_count
    parent = {root: None}
    order = [root]
    for vertex in order:
        for neighbor in tree[vertex]:
            if neighbor != parent[vertex]:
                parent[neighbor] = vertex
                order.append(neighbor)

    representatives = {}
    for vertex in reversed(order[1:]):
        above = parent[vertex]
        if vertex < leaf_count:
            representatives[above, vertex] = vertex
        else:
            child = next(neighbor for neighbor in tree[vertex] if neighbor != above)
            representatives[above, vertex] = representatives[vertex, child]
    for vertex in order:
        for child in tree[vertex]:
            if child != parent[vertex]:
                other = next(neighbor for neighbor in tree[vertex] if neighbor != child)
                representatives[child, vertex] = representatives[vertex, other]
    return representatives


def reconstruct(leaf_count, distances, eta=0):
    """Return adjacency lists for the unrooted binary tree on 0,...,n-1.

    Keys in distances are increasing integer pairs. Missing pairs can be
    absent or have value None. Arithmetic is exact when using Fraction.
    """
    if leaf_count < 4 or eta < 0:
        raise ValueError("expected at least four leaves and a nonnegative bound")
    incident_missing = set()
    for a, b in combinations(range(leaf_count), 2):
        if distances.get((a, b)) is None:
            if a in incident_missing or b in incident_missing:
                raise ValueError("missing pairs must form a matching")
            incident_missing.update((a, b))
    tree = {0: [leaf_count], 1: [leaf_count], 2: [leaf_count], leaf_count: [0, 1, 2]}
    for x in range(3, leaf_count):
        representatives = directed_representatives(tree, leaf_count)
        pointers = {}
        for vertex, directions in tree.items():
            if vertex < leaf_count:
                pointers[vertex] = directions[0]
            else:
                direction_for = {representatives[vertex, neighbor]: neighbor for neighbor in directions}
                partner = quartet_partner(x, *direction_for, distances, eta)
                pointers[vertex] = direction_for[partner]
        candidates = [(u, v) for u, v in pointers.items() if u < v and pointers[v] == u]
        if len(candidates) != 1:
            raise ValueError("quartet data do not specify a unique insertion edge")
        u, v = candidates[0]
        join = leaf_count + x - 2
        tree[u].remove(v)
        tree[v].remove(u)
        tree[u].append(join)
        tree[v].append(join)
        tree[join] = [u, v, x]
        tree[x] = [join]
    return tree
