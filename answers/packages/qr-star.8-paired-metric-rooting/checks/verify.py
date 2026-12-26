from fractions import Fraction as F
from itertools import combinations, product


def edge(x, y):
    return (min(x, y), max(x, y))


def adjacency(edges):
    tree = {}
    for x, y in edges:
        tree.setdefault(x, set()).add(y)
        tree.setdefault(y, set()).add(x)
    return tree


def from_arm(tree, v, first):
    arm = {edge(v, first)}
    stack = [(first, v)]
    while stack:
        child, parent = stack.pop()
        for next_node in tree[child] - {parent}:
            arm.add(edge(child, next_node))
            stack.append((next_node, child))
    return arm


def true_triplet(tree, leaves, root):
    """Determine the sister pair by rooting the graph and using LCA depth."""
    tree = {v: set(neighbors) for v, neighbors in tree.items()}
    a, b = root
    r = -10000
    tree[a].remove(b)
    tree[b].remove(a)
    tree[a].add(r)
    tree[b].add(r)
    tree[r] = {a, b}
    parent = {r: None}
    depth = {r: 0}
    stack = [r]
    while stack:
        v = stack.pop()
        for w in tree[v]:
            if w not in parent:
                parent[w] = v
                depth[w] = depth[v] + 1
                stack.append(w)

    def ancestors(v):
        result = {v}
        while parent[v] is not None:
            v = parent[v]
            result.add(v)
        return result

    return max(combinations(sorted(leaves), 2),
               key=lambda pair: max(depth[v] for v in ancestors(pair[0]) & ancestors(pair[1])))


def locate_root(edges, get_sisters):
    graph = adjacency(edges)
    directions = {}
    for v, neighbors in graph.items():
        if len(neighbors) == 3:
            directions[v] = {u: from_arm(graph, v, u) for u in neighbors}
    remaining = set(edges)
    queries = 0
    while len(remaining) > 1:
        weights = {}
        for v, arms in directions.items():
            if any(v in e for e in remaining):
                weights[v] = max(len(remaining & a) for a in arms.values())
        v = min(weights, key=lambda vi: (weights[vi], vi))
        assert weights[v] <= (len(remaining) + 1) // 2
        leaves = {}
        for u, arm in directions[v].items():
            leaves[u] = min(x for e in arm for x in e if len(graph[x]) == 1)
        sisters = get_sisters(graph, list(leaves.values()))
        out = next(u for u, taxon in leaves.items() if taxon not in sisters)
        remaining &= directions[v][out]
        assert remaining
        queries += 1
    return next(iter(remaining)), queries


def unrooted_trees(n):
    trees = [((0, -1), (1, -1), (2, -1))]
    trees = [tuple(edge(*e) for e in t) for t in trees]
    for taxon in range(3, n):
        next_trees = []
        for t in trees:
            v = min(x for e in t for x in e) - 1
            for a, b in t:
                next_trees.append(tuple(e for e in t if e != (a, b)) +
                                  (edge(a, v), edge(b, v), edge(taxon, v)))
        trees = next_trees
    return trees


def check_root_search():
    for n, count in [(3, 1), (4, 3), (5, 15), (6, 105), (7, 945)]:
        trees = unrooted_trees(n)
        assert len(trees) == len({frozenset(t) for t in trees}) == count
        for t in trees:
            for r in t:
                found, used = locate_root(t, lambda graph, leaves: true_triplet(graph, leaves, r))
                assert found == r
                assert used <= (len(t) - 1).bit_length()
    print("Root search agrees with the reference orientations.")


def integrated_rate(leaf, t, locus):
    t = F(t)
    first = (2, 1, 3)[leaf]
    middle = (4, 4, 3)[leaf]
    common = (t + max(0, t - 5)) if locus == 0 else (3 * t + 2 * max(0, t - 4))
    return first * min(t, 3) + middle * max(0, min(t, 7) - 3) + 5 * max(0, t - 7) + common


PAIRS = tuple(combinations(range(3), 2))
PENDANT = (800, 700, 0)


def gene_distances(sister, u, v, locus):
    return {p: sum(PENDANT[x] + integrated_rate(x, u if p == sister else v, locus) for x in p)
            for p in PAIRS}


def difference(metric, sister):
    a, b = sister
    c = next(x for x in range(3) if x not in sister)
    return metric[edge(a, c)] - metric[edge(b, c)]


def paired_positions(left, right):
    return {s: abs(difference(left, s) - difference(right, s)) for s in PAIRS}


def check_contrast():
    for a, b in product(PAIRS, repeat=2):
        left = gene_distances(a, 4 if a == (0, 1) else 8, 11, 0)
        right = gene_distances(b, F(13, 3) if b == (0, 1) else F(28, 3), F(43, 3), 1)
        applied = paired_positions(left, right)
        assert {s for s, value in applied.items() if value == 0} == ({a} if a == b else set())
        eta = F(1, 10)
        for errors in product((-eta, eta), repeat=6):
            noisy_left = {p: left[p] + e for p, e in zip(PAIRS, errors[:3])}
            noisy_right = {p: right[p] + e for p, e in zip(PAIRS, errors[3:])}
            noisy = paired_positions(noisy_left, noisy_right)
            for s in PAIRS:
                assert abs(applied[s] - noisy[s]) <= 4 * eta
                assert applied[s] != 0 or noisy[s] <= 4 * eta
                assert noisy[s] > 4 * eta or applied[s] <= 8 * eta
    a = (0, 1)
    left = gene_distances(a, 4, 11, 0)
    right = gene_distances(a, F(13, 3), F(43, 3), 1)
    assert min(left, key=left.get) != a and min(right, key=right.get) != a
    assert min(paired_positions(left, right), key=paired_positions(left, right).get) == a
    print("Exact offsets and bounded perturbations passed.")


def check_gaps():
    for failure in (F(1), F(3, 4), F(1, 2), F(1, 4), F(1, 100)):
        p, q = 1 - F(2, 3) * failure, failure / 3
        assert p ** 2 - q ** 2 == (1 - failure) * (1 - failure / 3)
        assert 1 - p ** 2 <= F(4, 3) * failure
    print("MSC zero-mass and low-ILS error formulas checked exactly.")


def check_matching():
    for m in range(2, 27):
        q = m if m % 2 else m-1
        pairs = []
        for j in range(q):
            row = [edge((j+i) % q, (j-i) % q) for i in range(1, q//2+1)]
            if m % 2 == 0:
                row.append(edge(j, m-1))
            assert len({v for e in row for v in e}) == 2*(m//2)
            pairs.extend(row)
        assert sorted(pairs) == list(combinations(range(m), 2))


if __name__ == "__main__":
    check_matching()
    check_root_search()
    check_contrast()
    check_gaps()
