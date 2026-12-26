"""Independent finite check using path lengths of reconciled gene edges."""
from fractions import Fraction as F
from math import perm, prod
from single import background_count, choices, match, orders, profile, signal, spine, threshold, units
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


def check_incidence():
    n = 12
    m = n // 2
    assert sorted(pair for t in range(n - 1) for pair in match(n, t, 0)) == list(
        combinations(range(n), 2))
    samples = [list(units(n, *spec)) for spec in choices(n)]
    assert len({frozenset(s) for s in samples}) == len(samples)
    assert len(samples) * len(set(orders(m))) == background_count(n)
    for a, b in [(0, n), (n, 0), (n, 1), (2, 2), (7, 4), (n - 1, n)]:
        clade = set(range(a)) | set(range(n, n + b))
        pairs = triples = quads = 0
        for blocks in samples:
            for (((u, v), z), x) in blocks:
                if {u, v} <= clade:
                    pairs += 1
                    if z in clade:
                        triples += 1
                        quads += x in clade
        p = F(a * b, 2 * (n - 1))
        assert F(pairs, len(samples)) == F((a + b) * (a + b - 1), 4 * (n - 1)) - p
        assert F(triples, len(samples)) == p * F(a + b - 2, 2 * n)
        assert F(quads, len(samples)) == p * F((a - 1) * (b - 1), n * (n - 1))


def check_prefixes():
    m = 8
    perms = set(orders(m))
    assert 2 * len(perms) == perm(m, 5) * (m - 5)
    hist = [0] * (1 << m)
    for order in perms:
        assert order[0] < order[1] and sorted(order) == list(range(m))
        mask = 1 << order[0]
        for i in order[1:]:
            mask |= 1 << i
            hist[mask] += 1
    for good in range((1 << m) - 1):
        r = good.bit_count()
        hits = sum(v for mask, v in enumerate(hist) if mask & good == mask)
        first = sum(F(perm(r, i), perm(m, i)) for i in range(2, 6))
        assert F(hits, len(perms)) <= first + F(perm(r, 5), perm(m, 5)) * F(max(r-5, 0), 2)
    for size in range(1, 12):
        for good in range((1 << size) - 1):
            runs = 0
            for i in range(size):
                while good & (1 << (i % size)):
                    runs += 1
                    i += 1
            r = good.bit_count()
            assert 2 * runs <= r * (r + 1)


def perfect(start, n):
    if n == 1:
        return start
    half = n // 2
    return perfect(start, half), perfect(start + half, half)


def reconcile(gene, species):
    levels = {}

    def species_map(tree, d):
        c = (frozenset([tree]) if isinstance(tree, int)
             else species_map(tree[0], d + 1) | species_map(tree[1], d + 1))
        levels[c] = d
        return c

    labels = species_map(species, 0)
    joins = []
    leaves = []

    def trace(tree):
        if isinstance(tree, int):
            leaves.append(tree)
            return frozenset([tree]), 0
        a, x = trace(tree[0])
        b, y = trace(tree[1])
        c = min((s for s in levels if a | b <= s), key=len)
        joins.append(c)
        return c, x + y + levels[a] + levels[b] - 2 * levels[c]

    root, crossings = trace(gene)
    assert root == labels and sorted(leaves) == sorted(labels)
    cost = crossings - len(levels) + 1
    by_clades = sum(len(c) - 1 - sum(j <= c for j in joins) for c in levels if c != labels)
    assert cost == by_clades
    return cost


def check_profiles():
    n, h = 8, 3
    host = perfect(0, 2 * n)
    comb = spine(range(2 * n))
    offset = 2 * n * (h + 1) - 2 * (2 * n - 1)
    for a, b in combinations(range(n), 2):
        gene = signal(n, a, b)
        assert reconcile(gene, host) == offset - (h + 1) + (a ^ b).bit_length()
        reconcile(gene, comb)
    scores = []
    for spec in choices(n):
        gene = spine(units(n, *spec))
        scores.append(reconcile(gene, host))
        reconcile(gene, comb)
    c = F(1, 4 * (n - 1))
    assert F(sum(scores), len(scores)) == offset + c * 2 * n * (h + 1 - (2 * n - 1))
    for h in (10, 11, 15):
        n = 1 << h
        m = n // 2
        w = (n - 1)**2 * m * 4 * prod(range(m - 5, m + 1)) // 2
        assert w == background_count(n)
        assert w >= n**6
        e = n * (n - 1) // 2
        assert threshold(n, e, 2 * h * e) - threshold(n, 0, 0) < F(w, 64 * n)
        assert threshold(n, e, 3) == threshold(n, e, 2)
    genes = profile(1024, [(2, 7)])
    for target in (1, 512):
        cherries = 0
        stack = [next(genes)]
        leaves = []
        while stack:
            tree = stack.pop()
            if isinstance(tree, int):
                leaves.append(tree)
            else:
                cherries += all(isinstance(x, int) for x in tree)
                stack.extend(tree)
        assert cherries == target
        assert sorted(leaves) == list(range(2048))


if __name__ == "__main__":
    check_incidence()
    check_prefixes()
    check_profiles()
    for n in (2, 3, 4):
        candidates = [tree_data(t, n) for t in trees(tuple(range(n)))]
        possible = tuple(combinations(range(n), 2))
        for size in range(len(possible) + 1):
            for edges in combinations(possible, size):
                check_graph(n, edges, candidates)
    print("Reconciliation, sampling and threshold checks passed.")
