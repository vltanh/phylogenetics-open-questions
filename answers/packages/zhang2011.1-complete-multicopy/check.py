"""Independent finite check using path lengths of reconciled gene edges."""
from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def trees(labels):
    if len(labels) == 1:
        return (labels[0],)
    result = []
    for size in range(len(labels) - 1):
        for rest in combinations(labels[1:], size):
            left = (labels[0], *rest)
            right = tuple(x for x in labels if x not in left)
            result.extend((a, b) for a in trees(left) for b in trees(right))
    return tuple(result)


def tree_data(tree, n):
    depths = [0] * (1 << n)

    def visit(node, depth):
        if isinstance(node, int):
            mask = 1 << node
        else:
            mask = visit(node[0], depth + 1) | visit(node[1], depth + 1)
        depths[mask] = depth
        clusters.append(mask)
        return mask

    clusters = []
    visit(tree, 0)
    lca = [min((c for c in clusters if mask & c == mask), key=int.bit_count)
           for mask in range(1 << n)]
    return depths, lca


def make_gene(n, edges, q, m_copies):
    # Leaves 0..n-1 may be reused as references to distinct leaf occurrences.
    children = []

    def join(a, b):
        children.append((a, b))
        return n + len(children) - 1

    root = 0
    for x in range(1, n):
        root = join(root, x)
    for u, v in edges:
        for _ in range(q):
            root = join(root, join(u, v))
    for x in range(n):
        degree = sum(x in edge for edge in edges)
        for _ in range(m_copies - q * degree):
            root = join(root, x)
    return children


def score(children, n, depths, lca):
    locations = [1 << x for x in range(n)]
    crossings = 0
    for a, b in children:
        u, v = locations[a], locations[b]
        p = lca[u | v]
        crossings += depths[u] + depths[v] - 2 * depths[p]
        locations.append(p)
    return crossings - (2 * n - 2)


def check_graph(n, edges, candidates):
    q = 2 * n * n + 1
    m_copies = q * len(edges) * n + 2 * n * n + 1
    gene = make_gene(n, edges, q, m_copies)
    scores = []
    for depths, lca in candidates:
        leaf = [depths[1 << i] for i in range(n)]
        shared = sum(depths[lca[(1 << u) | (1 << v)]] for u, v in edges)
        baseline = score(gene[:n - 1], n, depths, lca)
        cost = score(gene, n, depths, lca)
        assert cost == m_copies * sum(leaf) - q * shared + baseline
        distance = sum(leaf[u] + leaf[v] for u, v in edges) - 2 * shared
        scores.append((cost, sum(leaf), distance))
    if n & (n - 1) == 0:
        h = n.bit_length() - 1
        opt = min(s[0] for s in scores)
        best_distance = min(d for _, path, d in scores if path == n * h)
        assert all(p == n * h and d == best_distance for c, p, d in scores if c == opt)
        for k in range(2 * h * len(edges) + 1):
            bound = m_copies * n * h - q * len(edges) * h + q * (k // 2) + 2 * n * n
            assert (opt <= bound) == (best_distance <= k)


if __name__ == "__main__":
    count = 0
    for n in (2, 3, 4):
        candidates = [tree_data(t, n) for t in trees(tuple(range(n)))]
        possible = tuple(combinations(range(n), 2))
        for size in range(len(possible) + 1):
            for edges in combinations(possible, size):
                check_graph(n, edges, candidates)
                count += 1
    print(f"Checked {count} graphs and every associated species topology.")
