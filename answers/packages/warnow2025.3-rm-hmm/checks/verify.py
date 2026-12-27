"""Exact examples for the topology estimators."""

from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import prod


def probability_column(arcs, leaves, q, mu, column):
    out = Q(0)
    for labels in product(range(q), repeat=len(arcs) + 1):
        if tuple(labels[i] for i in leaves) == column:
            p = Q(1, q)
            for u, v in arcs:
                p *= (1 - (q - 1) * mu) if labels[u] == labels[v] else mu
            out += p
    return out


def leaf_distances(arcs, leaves):
    graph = [[] for _ in range(len(arcs) + 1)]
    for u, v in arcs:
        graph[u].append(v)
        graph[v].append(u)

    def distances(x, par, d, out):
        out[x] = d
        for y in graph[x]:
            if y != par:
                distances(y, x, d + 1, out)

    result = []
    for i, j in combinations(range(len(leaves)), 2):
        out = {}
        distances(leaves[i], -1, 0, out)
        result.append(out[leaves[j]])
    return result


def check_emissions():
    # Vertices 1 and 2 are siblings and parents of reticulation 3.
    leaves = (4, 5, 6)
    common = ((0, 1), (0, 2), (1, 4), (2, 5), (3, 6))
    tree_pair = [common + ((u, 3),) for u in (1, 2)]
    metrics = [leaf_distances(T, leaves) for T in tree_pair]
    assert metrics[0] != metrics[1]
    assert [sum(d)//2 for d in metrics] == [6, 6]
    count = 0
    for q in (2, 3):
        mu = Q(1, 2 * q + 1)
        for tree, metric in zip(tree_pair, metrics):
            law = {c: probability_column(tree, leaves, q, mu, c)
                   for c in product(range(q), repeat=3)}
            assert sum(law.values()) == 1
            for (i, j), distance in zip(combinations(range(3), 2), metric):
                match = sum(p for c, p in law.items() if c[i] == c[j])
                assert (q * match - 1) / (q - 1) == (1 - q * mu)**distance
                count += 1
    return count


def check_transition():
    for r in range(5):
        for p in (Q(1, 5), Q(1, 2), Q(3, 4)):
            states = range(1 << r)
            def transition(a, b):
                h = (a ^ b).bit_count()
                return p**h * (1-p)**(r-h)
            for a in states:
                assert sum(transition(a, b) for b in states) == 1
                assert sum(transition(b, a) for b in states) == 1
            for mask in states:
                eigenvalue = (1 - 2*p)**mask.bit_count()
                for a in states:
                    value = sum(transition(a, b)*(-1)**(b & mask).bit_count() for b in states)
                    assert value == eigenvalue * (-1)**(a & mask).bit_count()


def triple_shape(values, tolerance):
    tied = [(i, j) for i, j in combinations(range(3), 2)
            if abs(values[i] - values[j]) <= tolerance]
    if len(tied) == 1:
        return "cherry", next(i for i in range(3) if i not in tied[0])
    if not tied:
        return "four-cycle", min(range(3), key=values.__getitem__)
    return None


def determinant(matrix):
    size = len(matrix)
    return sum(
        (-1)**sum(p[i] > p[j] for i, j in combinations(range(size), 2))
        * prod(matrix[i][p[i]] for i in range(size))
        for p in permutations(range(size))
    )


def check_determinant_triples():
    # Include the 3_2-cycle signature with the cherry determinant below the tie.
    # Indices represent the ab, ac, bc pairs.
    examples = (
        ((Q(3, 16), Q(1, 8), Q(1, 8)), ("cherry", 0)),
        ((Q(1, 16), Q(1, 8), Q(1, 8)), ("cherry", 0)),
        ((Q(3, 16), Q(1, 8), Q(1, 16)), ("four-cycle", 2)),
    )
    tolerance = Q(1, 40)
    errors = (-tolerance/4, Q(0), tolerance/4)
    checked = 0
    for (values, (shape, index)), order, noise in product(
            examples, permutations(range(3)), product(errors, repeat=3)):
        observed = tuple(values[i] + error for i, error in zip(order, noise))
        assert triple_shape(observed, tolerance) == (shape, order.index(index))
        checked += 1
    assert triple_shape((0, tolerance, 2*tolerance), tolerance) is None
    assert triple_shape((0, 0, 0), tolerance) is None
    return checked


def check_determinant_bound():
    for k in (2, 3, 4):
        diagonal = tuple(tuple(Q(i == j, k) for j in range(k)) for i in range(k))
        uniform = tuple(tuple(Q(1, k*k) for _ in range(k)) for _ in range(k))
        matrices = [tuple(tuple(t*a + (1-t)*b for a, b in zip(row_a, row_b))
                          for row_a, row_b in zip(diagonal, uniform))
                    for t in (Q(0), Q(1, 7), Q(1, 2), Q(4, 5), Q(1))]
        for a, b in combinations(matrices, 2):
            delta = max(abs(x-y) for row_a, row_b in zip(a, b)
                        for x, y in zip(row_a, row_b))
            assert abs(determinant(a) - determinant(b)) <= Q(k, k**(k-1))*delta
    for sizes in product(range(1, 5), repeat=4):
        effective = Q(sum(sizes)**2, sum(s*s for s in sizes))
        assert effective >= Q(sum(sizes), max(sizes)) >= Q(len(sizes), max(sizes))

    # The pooled CFN correlation is the arithmetic mean. The correlation at
    # the mean displayed length is the geometric mean of the components.
    a, b = Q(1, 4), Q(1, 16)
    assert ((a+b)/2)**2 > a*b


def expand(n, tips, arcs, retics=0):
    """Reverse cherry reductions on the label set range(n)."""
    existing = tuple(tips)
    a = 1 + max(tips.values())
    b = a + 1
    if len(tips) == n:
        yield tuple(tips[i] for i in range(n)), arcs
    for x in existing:
        for y in range(n):
            if x == y:
                continue
            left = tips[x]
            leaves = {**tips, x: a, y: b}
            if y not in tips:
                yield from expand(n, leaves, arcs + ((left, a), (left, b)), retics)
            elif retics < n - 2:
                right = tips[y]
                parent, = [u for u, v in arcs if v == right]
                if parent == 0:
                    continue
                new = arcs + ((left, right), (left, a), (right, b))
                if any(sum(v == c for _, v in new) == 1 for u, c in new if u == parent):
                    yield from expand(n, leaves, new, retics + 1)


def canonical(leaves, arcs):
    """Minimize a rooted traversal encoding over all child orders."""
    adjacency = {}
    for u, v in arcs:
        adjacency.setdefault(u, []).append(v)
    forks = [u for u, children in adjacency.items() if len(children) == 2]

    def encode(order):
        graph = adjacency.copy()
        for u, flip in zip(forks, order):
            if flip:
                graph[u] = graph[u][::-1]
        queue = [0]
        pos = {0: 0}
        for u in queue:
            for v in graph.get(u, ()):
                if v not in pos:
                    pos[v] = len(queue)
                    queue.append(v)
        return (tuple(pos[x] for x in leaves),
                tuple(sorted((pos[u], pos[v]) for u, v in arcs)))

    return min(map(encode, product((False, True), repeat=len(forks))))


def check_profiles():
    for n in (2, 3, 4):
        found = {}
        for label in range(n):
            for leaves, arcs in expand(n, {label: 0}, ()):
                parents = {}
                for u, v in arcs:
                    parents.setdefault(v, []).append((u, v))
                profile = sorted(tuple(leaf_distances(switching, leaves))
                                 for switching in product(*parents.values()))
                assert len(profile) == len(set(profile))
                scale = min(map(min, profile))
                normalized = tuple(tuple(Q(x, scale) for x in d) for d in profile)
                code = canonical(leaves, arcs)
                assert found.setdefault(normalized, code) == code
        assert found


def check_sharpness():
    for k in (2, 3, 4, 5):
        c = Q(k, k**(k-1))
        original = Q(1, k**k)
        last = Q(0)
        for t in (Q(1, 100), Q(1, 10000), Q(1, 1000000)):
            table = [[Q(1, k)-t if i == j else t/(k-1) for i in range(k)]
                     for j in range(k)]
            assert all(sum(row) == Q(1, k) for row in table)
            slope = abs(original - determinant(table))/t
            assert last <= slope <= c
            last = slope
        assert c - last <= c/10000


def check_signs():
    def tests(row, m):
        _, b, c, d = row
        if max(abs(b-c), abs(c-d)) <= Q(1, m):
            return "JC"
        return "K2P" if abs(c-d) <= Q(1, m) else "K3P"

    rows = (
        ((Q(7, 10), Q(1, 10), Q(1, 10), Q(1, 10)), "JC"),
        ((Q(1, 2), Q(3, 10), Q(1, 10), Q(1, 10)), "K2P"),
        ((Q(2, 5), Q(3, 10), Q(1, 5), Q(1, 10)), "K3P"),
    )
    for row, truth in rows:
        for m in (30, 100):
            for shift in product((-2, 0, 2), repeat=3):
                noisy = [row[0]] + [x + Q(j, m*m) for x, j in zip(row[1:], shift)]
                assert tests(noisy, m) == truth
    lengths = (Q(1), Q(2))
    weight = Q(1, 3)
    assert weight*lengths[0] + (1-weight)*lengths[1] == Q(5, 3)


def main():
    check_emissions()
    check_transition()
    check_profiles()
    check_determinant_triples()
    check_determinant_bound()
    check_sharpness()
    check_signs()
    print("Exact checks passed for switchings, emissions, determinants and polynomial signs.")


if __name__ == "__main__":
    main()
