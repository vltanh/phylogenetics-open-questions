"""Construct a unit-edge binary network and one simple path per matrix entry."""
import itertools
import json
import sys


def validate(matrix):
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("expected a nonempty square matrix")
    if any(type(d) is not int or d < 0 for row in matrix for d in row):
        raise ValueError("expected nonnegative integers")
    for i in range(n):
        if matrix[i][i] or any(matrix[i][j] != matrix[j][i] for j in range(i)):
            raise ValueError("expected symmetry and zero diagonal")


def kraft(lengths):
    # Slots can be capped at the number of symbols still requiring slots.
    slots, previous = 1, 0
    for length in sorted(lengths):
        slots = min(len(lengths), slots << min(length - previous, len(lengths).bit_length()))
        if slots == 0:
            return False
        slots -= 1
        previous = length
    return True


def adjacencies(n, paths):
    graph = {v: set() for v in range(n)}
    for path in paths:
        for u, v in zip(path, path[1:]):
            graph.setdefault(u, set()).add(v)
            graph.setdefault(v, set()).add(u)
    return graph


def complete(n, paths):
    graph = adjacencies(n, paths)
    next_id = max(graph) + 1
    edges = [(u, v) for u in graph for v in graph[u] if u < v]
    for u, neighbors in graph.items():
        if u >= n and len(neighbors) == 2:
            a, b, c, d, port = range(next_id, next_id + 5)
            next_id += 5
            edges.extend([(a, c), (a, d), (b, c), (b, d), (c, d),
                          (a, port), (b, port), (u, port)])
    return {"order": next_id, "edges": edges, "paths": paths}


def route(matrix):
    """Use a separate binary prefix tree at each taxon when budgets permit."""
    n = len(matrix)
    next_id = n
    arms = {}
    height = (n - 2).bit_length()
    uniform = all(matrix[x][y] >= 2 * height + 1
                  for x, y in itertools.combinations(range(n), 2))
    for x in range(n):
        budgets = sorted((height if uniform else min(n - 2, (matrix[x][y] - 1) // 2), y)
                         for y in range(n) if y != x)
        if budgets[0][0] < 1 or not kraft([length for length, _ in budgets]):
            return None
        root = next_id
        next_id += 1
        children = {}
        code, previous = 0, 0
        for length, y in budgets:
            code <<= length - previous
            bits = format(code, '0%db' % length)
            arm = [x, root]
            for bit in bits[:-1]:
                key = (arm[-1], bit)
                if key not in children:
                    children[key] = next_id
                    next_id += 1
                arm.append(children[key])
            arms[x, y] = arm
            previous, code = length, code + 1
    paths = []
    for x, y in itertools.combinations(range(n), 2):
        left, right = arms[x, y], arms[y, x]
        internal_count = matrix[x][y] - len(left) - len(right) + 1
        mid = list(range(next_id, next_id + internal_count))
        next_id += internal_count
        paths.append(left + mid + right[::-1])
    return complete(n, paths)


def quotients(matrix):
    """Depth-first search over restricted-growth labels of internal positions."""
    n = len(matrix)
    pairs = sorted(itertools.combinations(range(n), 2), key=lambda p: matrix[p[0]][p[1]])
    # Partial paths store all assigned positions, including their initial taxon.
    stack = [(0, (), (pairs[0][0],), n)]
    while stack:
        i, done, current, fresh = stack.pop()
        x, y = pairs[i]
        closing = len(current) == matrix[x][y]
        choices = [y] if closing else range(n, fresh + 1)
        graph = adjacencies(n, (*done, current))
        u = current[-1]
        neighbors = graph.get(u, set())
        for v in choices:
            if v in current:
                continue
            if v not in neighbors:
                if len(neighbors) == (1 if u < n else 3):
                    continue
                if len(graph.get(v, set())) == (1 if v < n else 3):
                    continue
            extended = (*current, v)
            next_id = max(fresh, v + 1)
            if closing:
                paths = (*done, extended)
                if i + 1 == len(pairs):
                    return complete(n, paths)
                stack.append((i + 1, paths, (pairs[i + 1][0],), next_id))
            else:
                stack.append((i, done, extended, next_id))
    return None


def cherry_three(matrix):
    # Called on three taxa when some pair shares a neighbor.
    n = 3
    x, y = next((i, j) for i, j in itertools.combinations(range(n), 2) if matrix[i][j] == 2)
    z = 3 - x - y
    b, c = matrix[x][z], matrix[y][z]
    if min(b, c) <= 3 and b != c:
        return None
    u, w, v = 3, 4, 5
    if b == c == 2:
        routes = [[x, u, y], [x, u, z], [y, u, z]]
    elif b == c == 3:
        routes = [[x, u, y], [x, u, w, z], [y, u, w, z]]
    else:
        middle = {}
        fresh = 6
        for d in {b, c}:
            middle[d] = list(range(fresh, fresh + d - 4))
            fresh += d - 4
        routes = [[x, u, y], [x, u, w, *middle[b], v, z], [y, u, w, *middle[c], v, z]]
    return complete(n, [p if p[0] < p[-1] else p[::-1] for p in routes])


def realize(matrix):
    validate(matrix)
    n = len(matrix)
    if n == 1:
        return complete(n, [])
    if any(matrix[x][y] == 0 for x, y in itertools.combinations(range(n), 2)):
        return None
    if n == 2:
        return complete(2, [[0, *range(2, matrix[0][1] + 1), 1]])
    if any(not kraft([d - 1 for y, d in enumerate(row) if y != x])
           for x, row in enumerate(matrix)):
        return None
    if n == 3 and any(2 in row for row in matrix):
        return cherry_three(matrix)
    return route(matrix) or quotients(matrix)


if __name__ == "__main__":
    json.dump(realize(json.load(sys.stdin)), sys.stdout)
    print()
