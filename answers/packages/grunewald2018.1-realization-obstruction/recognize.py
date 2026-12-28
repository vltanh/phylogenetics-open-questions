"""Exact sparse triplet-cover graph recognition and obstruction certificates.

The Hall-median equivalence is Dress--Steel (2009). This implementation checks
the resulting finite conditions; it does not implement a tree constructor.
"""
from itertools import combinations
from collections import deque


def canon_edges(edges):
    return {tuple(sorted(e)) for e in edges if len(set(e)) == 2}


def triangle_list(n, edges):
    es = canon_edges(edges)
    return [t for t in combinations(range(n), 3)
            if all(tuple(p) in es for p in combinations(t, 2))]


def necklace(m):
    if m < 4:
        raise ValueError("m must be at least four")
    blocks = [(i, (i + 1) % m, m + i) for i in range(m)]
    return 2 * m, canon_edges(p for t in blocks for p in combinations(t, 2))


def doily():
    points = list(combinations(range(6), 2))
    edges = {(i, j) for i, j in combinations(range(15), 2)
             if set(points[i]).isdisjoint(points[j])}
    return points, edges


def repaired_example():
    points, edges = doily()
    # points[0]={0,1}, points[1]={0,2}: two nonadjacent doily points.
    # Identify them with opposite cycle vertices 0 and 2.
    rename = {0: 0, 2: 1, 1: 15, 3: 16, 4: 17, 5: 18, 6: 19, 7: 20}
    _, e2 = necklace(4)
    return 21, edges | canon_edges((rename[a], rename[b]) for a, b in e2)


def bfs_certificate(n, edges, removed):
    adjacency = [set() for _ in range(n)]
    for a, b in edges:
        adjacency[a].add(b)
        adjacency[b].add(a)
    root = next(v for v in range(n) if v != removed)
    rank = [n] * n
    parent = list(range(n))
    rank[root] = 0
    queue = deque([root])
    while queue:
        u = queue.popleft()
        for v in sorted(adjacency[u]):
            if v == removed or rank[v] != n:
                continue
            rank[v] = rank[u] + 1
            parent[v] = u
            queue.append(v)
    if any(rank[v] == n for v in range(n) if v != removed):
        raise ValueError("vertex deletion disconnects graph")
    return root, parent, rank


def verify_graph(n, edges):
    edges = canon_edges(edges)
    ts = triangle_list(n, edges)
    edge_multiplicity = {e: 0 for e in edges}
    for t in ts:
        for e in combinations(t, 2):
            edge_multiplicity[e] += 1
    assert set().union(*(set(t) for t in ts)) == set(range(n))
    assert all(v == 1 for v in edge_multiplicity.values())
    assert all(len(set(a) & set(b)) <= 1 for a, b in combinations(ts, 2))
    certs = [bfs_certificate(n, edges, d) for d in range(n)]
    for d, (root, parent, rank) in enumerate(certs):
        assert root != d
        assert rank[root] == 0
        for v in range(n):
            if v in (root, d):
                continue
            assert parent[v] != d
            assert tuple(sorted((v, parent[v]))) in edges
            assert rank[parent[v]] < rank[v]
    return ts, certs


def pair_deleted_matching(n, triples, deleted):
    """Return an SDR, or a nonempty family violating the original surplus-2 condition."""
    deleted = set(deleted)
    owner = {}
    chosen = {}
    def augment(i, seen):
        for v in triples[i]:
            if v in deleted or v in seen:
                continue
            seen.add(v)
            if v not in owner or augment(owner[v], seen):
                owner[v] = i
                chosen[i] = v
                return True
        return False
    for i in range(len(triples)):
        if not augment(i, set()):
            # Alternating closure from this unmatched left vertex.
            left = {i}
            right = set()
            q = deque([i])
            while q:
                a = q.popleft()
                for v in triples[a]:
                    if v in deleted or v in right:
                        continue
                    right.add(v)
                    if v in owner and owner[v] not in left:
                        left.add(owner[v])
                        q.append(owner[v])
            full_union = set().union(*(set(triples[j]) for j in left))
            assert len(full_union) < len(left) + 2
            return None, sorted(left)
    return chosen, None


def recognize(n, edges):
    """Exact recognition using the published Hall-median theorem.

    Returns a decision and a checkable rejection certificate. Positive answers
    certify existence; this routine does not construct the realizing tree.
    Time O(n^4) with elementary augmenting paths, memory O(n^3).
    """
    edges = canon_edges(edges)
    if n < 3 or any(a < 0 or b >= n for a, b in edges):
        raise ValueError("simple graph on {0,...,n-1}, n>=3 required")
    ts = triangle_list(n, edges)
    if len(ts) != n - 2:
        return False, {"reason": "triangle_count", "actual": len(ts), "required": n - 2}
    covered = canon_edges(e for t in ts for e in combinations(t, 2))
    if covered != edges:
        return False, {"reason": "uncovered_edge", "edge": min(edges - covered)}
    used = set().union(*(set(t) for t in ts))
    if used != set(range(n)):
        return False, {"reason": "uncovered_vertex", "vertex": min(set(range(n)) - used)}
    for deleted in combinations(range(n), 2):
        sdr, bad = pair_deleted_matching(n, ts, deleted)
        if bad is not None:
            family = [ts[i] for i in bad]
            union = sorted(set().union(*(set(t) for t in family)))
            return False, {"reason": "hall", "deleted": deleted,
                           "triangles": family, "union": union}
    return True, {"reason": "all_pair_deleted_matchings"}


if __name__ == "__main__":
    import json
    for name, (n, es) in [("necklace4", necklace(4)), ("count_repaired", repaired_example())]:
        yes, certificate = recognize(n, es)
        print(json.dumps({"name": name, "n": n, "edges": len(es),
                          "realizable": yes, "certificate": certificate}))
