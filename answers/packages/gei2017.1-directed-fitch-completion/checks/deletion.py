"""Delete arcs to obtain a directed Fitch graph on vertices 0 through n-1."""

from itertools import product


def closure(rows):
    """Reflexive transitive closure of a relation represented by row bitsets."""
    result = [row | (1 << i) for i, row in enumerate(rows)]
    for k in range(len(rows)):
        for i in range(len(rows)):
            if result[i] >> k & 1:
                result[i] |= result[k]
    return tuple(result)


def conflicts(rows):
    """Yield incomparable pairs with a common predecessor."""
    for row in rows:
        for u in range(len(rows)):
            if not (row >> u & 1):
                continue
            for v in range(u + 1, len(rows)):
                if row >> v & 1 and not (rows[u] >> v & 1 or rows[v] >> u & 1):
                    yield u, v


def certificate(rows):
    """Give leaf addresses and the marked prefixes of a terminal preorder."""
    n = len(rows)
    words = []
    for row in rows:
        word = [0] * (row.bit_count() + 1)
        for y, other in enumerate(rows):
            if row >> y & 1:
                word[other.bit_count()] |= 1 << y
        words.append(tuple(word))
    paths = [word + ((1 << n) + x,) for x, word in enumerate(words)]
    return paths, set(words)


def delete(n, arcs, k):
    """Return retained arcs, paths and marks if at most k deletions suffice."""
    if n < 0 or k < 0 or any(x == y or min(x, y) < 0 or max(x, y) >= n for x, y in arcs):
        raise ValueError("Expected nonnegative sizes and a loopless digraph")
    missing = tuple(sum(1 << v for v in range(n) if (u, v) not in arcs)
                    for u in range(n))
    stack = [closure(missing)]
    while stack:
        rows = stack.pop()
        cost = sum((r ^ m).bit_count() for r, m in zip(rows, missing))
        if cost > k:
            continue
        pair = next(conflicts(rows), None)
        if pair is None:
            kept = {(u, v) for u, v in arcs if not rows[u] >> v & 1}
            return kept, *certificate(rows)
        for u, v in (pair, pair[::-1]):
            child = list(rows)
            child[u] |= 1 << v
            stack.append(closure(child))
    return None


def layout_instance(n, demand):
    """Construct the semicomplete deletion input of an arrangement instance."""
    if n < 0 or any(i == j or min(i, j) < 0 or max(i, j) >= n for i, j in demand):
        raise ValueError("Expected a loopless demand matrix")
    size = n * n + n + 1
    arcs = {(x, y) for x in range(size) for y in range(size) if x != y}
    arcs.difference_update((n, j) for j in range(n))
    for i, j in product(range(n), repeat=2):
        h = n + 1 + i*n + j
        arcs.remove((h, i))
        if (i, j) in demand:
            arcs.remove((h, j))
    fixed = (n + 1) * n * (n - 1) // 2 - len(demand)
    return size, arcs, fixed


def layout_graph(p, demand):
    """Keep the maximal graph respecting the original positions p."""
    n = len(p)
    if sorted(p) != list(range(n)):
        raise ValueError("Expected a permutation of the positions")
    levels = [*p, n]
    for i, j in product(range(n), repeat=2):
        levels.append(max(p[i], p[j]) if (i, j) in demand else p[i])
    return {(x, y) for x, l in enumerate(levels) for y in range(len(levels))
            if x != y and (y >= n or l < p[y])}
