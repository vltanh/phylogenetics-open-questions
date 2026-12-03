"""Exact reference implementation for full-taxon, protected-edge BNNI."""

from fractions import Fraction
from functools import lru_cache


def edge(a, b):
    return tuple(sorted((a, b)))


def connect(tree, a, b):
    tree.setdefault(a, set()).add(b)
    tree.setdefault(b, set()).add(a)


def disconnect(tree, a, b):
    tree[a].remove(b)
    tree[b].remove(a)


def copy_tree(tree):
    return {a: set(neighbors) for a, neighbors in tree.items()}


def edges(tree):
    return sorted((a, b) for a in tree for b in tree[a] if a < b)


def leaves(tree):
    return sorted(a for a in tree if len(tree[a]) == 1)


def distances(tree, a):
    result = {a: 0}
    stack = [a]
    while stack:
        b = stack.pop()
        for c in tree[b] - result.keys():
            result[c] = result[b] + 1
            stack.append(c)
    return result


def internode_matrix(tree):
    result = {}
    for a in leaves(tree):
        lengths = distances(tree, a)
        for b in leaves(tree):
            if a < b:
                result[a, b] = lengths[b] - 1
    return result


def bme(tree, matrix):
    return sum(Fraction(matrix.get(pair, 0)) / (1 << k)
               for pair, k in internode_matrix(tree).items())


def expand(scaffold):
    """Resolve each port star, marking exactly the edges of the input."""
    tree = copy_tree(scaffold)
    protected = set(edges(scaffold))
    fresh = max(tree) + 1
    for vertex in sorted(scaffold):
        while len(tree[vertex]) > 3:
            a, b = sorted(tree[vertex])[:2]
            for port in (a, b):
                disconnect(tree, vertex, port)
                connect(tree, fresh, port)
                if edge(vertex, port) in protected:
                    protected.remove(edge(vertex, port))
                    protected.add(edge(fresh, port))
            connect(tree, fresh, vertex)
            fresh += 1
    return tree, protected


def nni(tree, protected, a, b, p, q):
    """Swap the branches a--p and b--q. The move center is a--b."""
    if edge(a, b) in protected:
        raise ValueError("The NNI center is a required split")
    proposed = copy_tree(tree)
    marks = set(protected)
    for old, new, port in ((a, b, p), (b, a, q)):
        disconnect(proposed, old, port)
        if edge(old, port) in marks:
            marks.remove(edge(old, port))
            marks.add(edge(new, port))
    connect(proposed, a, q)
    connect(proposed, b, p)
    return proposed, marks


def legal_moves(tree, protected, matrix):
    """Yield exact score changes using memoized balanced branch averages."""
    @lru_cache(maxsize=None)
    def average(left, right):
        a, a_parent = left
        b, b_parent = right
        if len(tree[a]) != 1:
            return sum(average((child, a), right) for child in tree[a] if child != a_parent) / 2
        if len(tree[b]) != 1:
            return sum(average(left, (child, b)) for child in tree[b] if child != b_parent) / 2
        return Fraction(matrix.get(edge(a, b), 0))

    for a, b in edges(tree):
        if len(tree[a]) == 1 or len(tree[b]) == 1 or (a, b) in protected:
            continue
        x, y = sorted(tree[a] - {b})
        z, w = sorted(tree[b] - {a})
        x, y, z, w = (x, a), (y, a), (z, b), (w, b)
        old = average(x, y) + average(z, w)
        yield (average(x, z) + average(y, w) - old) / 4, (a, b, y[0], z[0])
        yield (average(x, w) + average(y, z) - old) / 4, (a, b, y[0], w[0])


def refine(scaffold, matrix, relative_tolerance):
    """Return a feasible refinement with no improving legal move beyond tolerance."""
    if not 0 < relative_tolerance < 1:
        raise ValueError("The relative tolerance must be between zero and one")
    tree, protected = expand(scaffold)
    current = bme(tree, matrix)
    while current > 0:
        change, move = min(legal_moves(tree, protected, matrix), default=(0, None))
        if change >= -relative_tolerance * current:
            break
        tree, protected = nni(tree, protected, *move)
        current += change
    return tree, protected, current


def split(tree, a, b):
    side = set()
    stack = [(a, b)]
    while stack:
        vertex, parent = stack.pop()
        if len(tree[vertex]) == 1:
            side.add(vertex)
        stack.extend((other, vertex) for other in tree[vertex] if other != parent)
    return frozenset({frozenset(side), frozenset(set(leaves(tree)) - side)})


def splits(tree):
    return {split(tree, a, b) for a, b in edges(tree)}


def balanced_backbone(tips, fresh):
    """A binary backbone of logarithmic diameter on at least three tips."""
    tree = {}

    def join(part):
        nonlocal fresh
        if len(part) == 1:
            return part[0]
        mid = len(part) // 2
        left, right = join(part[:mid]), join(part[mid:])
        root = fresh
        fresh += 1
        connect(tree, root, left)
        connect(tree, root, right)
        return root

    mid = len(tips) // 2
    connect(tree, join(tips[:mid]), join(tips[mid:]))
    return tree, fresh


def maxcut_instance(vertices, graph_edges):
    """Return the degree-four scaffold, block ports and integer dissimilarities."""
    n = 1 << (3 * vertices - 1).bit_length()
    ports = tuple(range(n, n + vertices))
    tips = (*ports, *range(3 * vertices, n))
    tree, _ = balanced_backbone(tips, n + vertices)
    matrix = {}
    for i, j in graph_edges:
        h = distances(tree, ports[i])[ports[j]] - 1
        for k in (0, 1):
            matrix[3 * i + k, 3 * j + k] = 1 << h
    penalty = 4 * sum(matrix.values()) + 1
    for i, port in enumerate(ports):
        for k in range(3):
            connect(tree, port, 3 * i + k)
        matrix[3 * i, 3 * i + 1] = penalty
    return tree, ports, matrix, penalty


def maxcut_refinement(scaffold, ports, state):
    tree = copy_tree(scaffold)
    fresh = max(scaffold) + 1
    for i, (port, near) in enumerate(zip(ports, state)):
        for k in set(range(3)) - {near}:
            disconnect(tree, port, 3 * i + k)
            connect(tree, fresh, 3 * i + k)
        connect(tree, port, fresh)
        fresh += 1
    return tree
