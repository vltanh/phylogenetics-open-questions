"""Recover hidden source trees, then solve their prime dense positive-triplet instance."""

from itertools import combinations, combinations_with_replacement, permutations

from reduce import hybrid, node, shared_proper, triplets


def build(X, rows):
    if len(X) == 1:
        return next(iter(X))
    adj = {x: set() for x in X}
    for a, b, _ in rows:
        adj[a].add(b)
        adj[b].add(a)
    left = set(X)
    parts = []
    while left:
        root = left.pop()
        component = {root}
        stack = [root]
        while stack:
            new = adj[stack.pop()] & left
            left -= new
            stack.extend(new)
            component.update(new)
        parts.append(component)
    # A consistent full singly resolved table forces a unique binary tree.
    if len(parts) != 2:
        return None
    children = [build(S, [t for t in rows if set(t) <= S]) for S in parts]
    return None if None in children else node(*children)


def local_tables():
    """Index binary quartet pairs by the observed outgroups in each deletion."""
    # An outgroup followed by a second outgroup, or a pair of cherries.
    shapes = [
        tuple(j if i == t else i for t in range(4))
        for i, j in permutations(range(4), 2)
    ]
    shapes.extend([(1, 0, 3, 2), (2, 3, 0, 1), (3, 2, 1, 0)])
    tables = {}
    for u, v in combinations_with_replacement(shapes, 2):
        key = tuple(tuple(sorted(set(q))) for q in zip(u, v))
        if key in tables:
            raise AssertionError("ambiguous local reconstruction")
        tables[key] = u
    return tables


TABLES = local_tables()


def decode(X, rows):
    """Return a representative ordered pair and the number of independent flips."""
    if len(X) < 3:
        raise ValueError("at least three explicit taxa are required")
    cells = {t: [] for t in combinations(sorted(X), 3)}
    rows = set(rows)
    for a, b, c in rows:
        t = tuple(sorted((a, b, c)))
        if a >= b or t not in cells:
            raise ValueError("need distinct taxa and sorted cherry endpoints")
        cells[t].append(c)
    if any(len(cell) not in (1, 2) for cell in cells.values()):
        return None
    for values in cells.values():
        values.sort()
    edges = {t: [] for t, calls in cells.items() if len(calls) == 2}
    for Q in combinations(sorted(X), 4):
        keys = [Q[:i] + Q[i + 1 :] for i in range(4)]
        masks = tuple(tuple(Q.index(c) for c in cells[t]) for t in keys)
        if masks not in TABLES:
            return None
        first = TABLES[masks]
        bits = [
            (t, int(first[i] != masks[i][0])) for i, t in enumerate(keys) if t in edges
        ]
        if bits:
            u, base = bits[0]
            for t, bit in bits[1:]:
                edges[u].append((t, base ^ bit))
                edges[t].append((u, base ^ bit))
    flips = {}
    components = 0
    for t in edges:
        if t in flips:
            continue
        components += 1
        flips[t] = 0
        queue = [t]
        while queue:
            u = queue.pop()
            for v, parity in edges[u]:
                value = flips[u] ^ parity
                if v in flips:
                    if flips[v] != value:
                        return None
                else:
                    flips[v] = value
                    queue.append(v)

    def calls(side):
        for t, pair in cells.items():
            z = pair[side ^ flips[t]] if t in flips else pair[0]
            a, b = (u for u in t if u != z)
            yield a, b, z

    a, b = (build(X, list(calls(i))) for i in range(2))
    if a is None or b is None or triplets(a) | triplets(b) != rows:
        return None
    return (a, b), components


def recover(X, rows):
    """Return binary trees whose complete profile union equals rows."""
    solution = decode(X, rows)
    return solution[0] if solution else None


def explanations(X, rows):
    """Count unordered binary explanations up to exchanging the trees."""
    solution = decode(X, rows)
    return 0 if not solution else 1 << max(0, solution[1] - 1)


def simple_optimum(X, rows):
    pair = recover(X, rows)
    if pair is None:
        raise ValueError("the input is not the union of two binary profiles")
    a, b = pair
    if shared_proper(a, b):
        raise ValueError("the positive table has a nontrivial common cluster")
    return hybrid(a, b), pair
