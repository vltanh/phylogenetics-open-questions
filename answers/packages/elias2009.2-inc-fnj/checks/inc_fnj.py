"""Fast Neighbor Joining on disjoint distance cliques followed by constrained INC."""

from collections import deque
from itertools import combinations
from math import inf, isfinite, log


def add_edge(tree, a, b):
    tree.setdefault(a, set()).add(b)
    tree.setdefault(b, set()).add(a)


def edge(a, b):
    return (min(a, b), max(a, b))


def rooted_order(tree, root):
    parent = {root: None}
    order = [root]
    for a in order:
        for b in tree[a]:
            if b != parent[a]:
                parent[b] = a
                order.append(b)
    return parent, order


def fnj(matrix, leaves, use_fnj=True):
    """Join a local matrix in quadratic time, or use cubic full-search NJ."""
    size = len(leaves)
    if size == 1:
        return {leaves[0]: set()}, 0
    if size == 2:
        tree = {}
        add_edge(tree, *leaves)
        return tree, 0
    distances = [[0] * (2 * size) for _ in range(2 * size)]
    sums = [0] * (2 * size)
    active = list(range(size))
    for i in active:
        distances[i][:size] = [matrix[leaves[i]][j] for j in leaves]
        sums[i] = sum(distances[i][:size])
    tree = {}
    evaluations = 0

    def score(i, j):
        nonlocal evaluations
        evaluations += 1
        return (len(active) - 2) * distances[i][j] - sums[i] - sums[j]

    def visible(i):
        j = min((score(i, j), j) for j in active if j != i)[1]
        return edge(i, j)

    candidates = {visible(i) for i in active} if size > 3 and use_fnj else set()
    labels = list(leaves)
    next_label = len(matrix)
    while len(active) > 3:
        pairs = candidates if use_fnj else combinations(active, 2)
        _, i, j = min((score(i, j), i, j) for i, j in pairs)
        add_edge(tree, next_label, labels[i])
        add_edge(tree, next_label, labels[j])
        new = len(labels)
        labels.append(next_label)
        next_label += 1
        active = [k for k in active if k != i and k != j]
        for k in active:
            updated = (distances[i][k] + distances[j][k] - distances[i][j]) / 2
            distances[k][new] = distances[new][k] = updated
            sums[k] += updated - distances[i][k] - distances[j][k]
            sums[new] += updated
        active.append(new)
        if use_fnj and len(active) > 3:
            candidates = {pair for pair in candidates if i not in pair and j not in pair}
            candidates.add(visible(new))
    for k in active:
        add_edge(tree, next_label, labels[k])
    return tree, evaluations


def minimum_spanning_order(matrix):
    """Dense Prim order, with one short edge joining each leaf to the prefix."""
    n = len(matrix)
    costs = [inf] * n
    parent = [None] * n
    remaining = set(range(n))
    costs[0] = 0
    order = []
    q0 = 0
    while remaining:
        a = min((costs[i], i) for i in remaining)[1]
        if not isfinite(costs[a]):
            raise ValueError("Finite distances do not connect all taxa")
        q0 = max(q0, costs[a])
        order.append(a)
        remaining.remove(a)
        for b in remaining:
            if matrix[a][b] < costs[b]:
                costs[b], parent[b] = matrix[a][b], a
    return order, parent, q0


def disjoint_cliques(matrix, q, cap=None):
    """Greedily extend each clique by filtering candidates after every addition."""
    remaining = set(range(len(matrix)))
    while remaining:
        feasible = [i for i in range(len(matrix)) if i in remaining]
        group = []
        while feasible and (cap is None or len(group) < cap):
            a = feasible[0]
            group.append(a)
            remaining.remove(a)
            feasible = [b for b in feasible[1:] if matrix[a][b] <= q]
        yield group


def constraint_split(reference, x, present):
    """Return the two parts of the edge receiving x in the restricted constraint."""
    if len(present) < 3:
        return None
    parent, order = rooted_order(reference, x)
    count = {a: int(a in present) for a in order}
    for a in reversed(order[1:]):
        count[parent[a]] += count[a]
    u = x
    while True:
        children = [v for v in reference[u] if v != parent[u] and count[v]]
        if len(children) == 2:
            break
        u = children[0]
    todo = [children[0]]
    left = set()
    for a in todo:
        if a in present:
            left.add(a)
        todo.extend(v for v in reference[a] if v != parent[a])
    return left, present - left


def permitted(tree, parts):
    """Compute all edges that project to the required edge of the restriction."""
    if parts is None:
        return None
    left, right = parts
    a, b = min(left), min(right)
    parent, _ = rooted_order(tree, a)
    path = [b]
    while path[-1] != a:
        path.append(parent[path[-1]])
    path.reverse()
    projection = {u: i for i, u in enumerate(path)}
    todo = deque(path)
    while todo:
        u = todo.popleft()
        for v in tree[u]:
            if v not in projection:
                projection[v] = projection[u]
                todo.append(v)
    i = max(projection[u] for u in left)
    j = min(projection[u] for u in right)
    if i >= j:
        raise ValueError("Constraint disagrees with the earlier insertions")
    valid = {edge(path[k], path[k + 1]) for k in range(i, j)}
    for u, k in projection.items():
        if i < k < j:
            valid.update(edge(u, v) for v in tree[u] if projection[v] == k)
    return valid


def local_votes(witnesses, matrix, x, threshold):
    """One quartet per internal vertex, with all six pairs inside the threshold."""
    votes = {}
    for u, directions in witnesses.items():
        items = sorted(directions.items())
        taxa = [leaf for _, leaf in items]
        if any(matrix[a][b] > threshold for a, b in combinations(taxa + [x], 2)):
            continue
        a, b, c = taxa
        scores = (matrix[x][a] + matrix[b][c], matrix[x][b] + matrix[a][c],
                  matrix[x][c] + matrix[a][b])
        wins = min(range(3), key=scores.__getitem__)
        votes[u] = items[wins][0]
    return votes


def best_edge(tree, votes, allowed):
    """Use score differences at neighboring edges for one linear traversal."""
    start = next(a for a in tree if len(tree[a]) == 1)
    parent, order = rooted_order(tree, start)
    scores = {}
    best = None
    for a in order[1:]:
        u = parent[a]
        incoming_score = 0 if u == start else scores[u]
        direction = votes.get(u)
        score = incoming_score + int(direction == a) - int(direction == parent[u] and u in votes)
        scores[a] = score
        candidate = edge(u, a)
        if allowed is None or candidate in allowed:
            key = (-score, candidate)
            if best is None or key < best:
                best = key
    if best is None:
        raise ValueError("No edge satisfies the constraint")
    return best[1]


def insert(tree, witnesses, prefix, spanning_parent, a, b, x, new, n):
    """Update directional leaf witnesses via a short spanning-tree crossing."""
    side = {a}
    todo = [a]
    for u in todo:
        for v in tree[u]:
            if v != b and v not in side:
                side.add(v)
                todo.append(v)
    for v in prefix[1:]:
        u = spanning_parent[v]
        if (u in side) != (v in side):
            first, second = (u, v) if u in side else (v, u)
            break
    else:
        raise ValueError("The spanning-tree prefix did not cross the selected edge")
    tree[a].remove(b)
    tree[b].remove(a)
    if a >= n:
        witnesses[a][new] = witnesses[a].pop(b)
    if b >= n:
        witnesses[b][new] = witnesses[b].pop(a)
    add_edge(tree, new, a)
    add_edge(tree, new, b)
    add_edge(tree, new, x)
    witnesses[new] = {a: first, b: second, x: x}


def reconstruct(matrix, use_fnj=True, cap=None):
    """Return an unrooted tree and local solver statistics from a distance matrix."""
    n = len(matrix)
    if n < 3 or any(len(row) != n for row in matrix):
        raise ValueError("Expected a square matrix with at least three taxa")
    if any(matrix[i][i] != 0 for i in range(n)):
        raise ValueError("The diagonal must be zero")
    if any(not (0 <= matrix[a][b] == matrix[b][a]) for a, b in combinations(range(n), 2)):
        raise ValueError("Expected symmetric nonnegative distances")
    if cap is not None and cap < 1:
        raise ValueError("Clique cap must be positive")
    order, parent, q0 = minimum_spanning_order(matrix)
    threshold = 8 * q0
    group_for_leaf = {}
    references = []
    group_sizes = []
    calls = 0
    for group in disjoint_cliques(matrix, threshold, cap):
        ref, work = fnj(matrix, group, use_fnj)
        group_sizes.append(len(group))
        calls += work
        for a in group:
            group_for_leaf[a] = len(references)
        references.append(ref)
    present = [set() for _ in references]
    tree = {}
    witnesses = {n: {a: a for a in order[:3]}}
    for a in order[:3]:
        add_edge(tree, n, a)
        present[group_for_leaf[a]].add(a)
    for i, x in enumerate(order[3:], 3):
        group = group_for_leaf[x]
        split = constraint_split(references[group], x, present[group])
        allowed = permitted(tree, split)
        votes = local_votes(witnesses, matrix, x, threshold)
        a, b = best_edge(tree, votes, allowed)
        insert(tree, witnesses, order[:i], parent, a, b, x, n + i - 2, n)
        present[group].add(x)
    return tree, group_sizes, calls


def jc_distances(sequences):
    """JC4 mismatch correction. A saturated estimate is positive infinity."""
    n = len(sequences)
    length = len(sequences[0])
    if not length or any(len(sequence) != length for sequence in sequences):
        raise ValueError("Expected a nonempty alignment of equal-length sequences")
    matrix = [[0.0] * n for _ in range(n)]
    for a, b in combinations(range(n), 2):
        mismatch = sum(x != y for x, y in zip(sequences[a], sequences[b])) / length
        matrix[a][b] = matrix[b][a] = (-0.75 * log(1 - 4 * mismatch / 3)
                                      if mismatch < 0.75 else inf)
    return matrix
