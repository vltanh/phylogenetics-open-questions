"""Quadratic reconstruction from exact local splits.

Taxa are distinct nonnegative integers. The adjacency lists use negative
internal labels. The oracle returns a bipartition of its four arguments as
a frozenset of two frozensets, or None for an unresolved quartet.
"""

from reconstruct import split


def budget(n):
    return max(n - 3, 0) * max(3 * n - 7, 0) // 4


def representatives(tree):
    """Return a taxon on the second vertex's side of each oriented edge."""
    root = next(iter(tree))
    order = [root]
    parent = {root: None}
    for u in order:
        for v in tree[u]:
            if v != parent[u]:
                parent[v] = u
                order.append(v)

    rep = {}
    for v in reversed(order[1:]):
        u = parent[v]
        if v >= 0:
            rep[u, v] = v
        else:
            child = next(w for w in tree[v] if w != u)
            rep[u, v] = rep[v, child]
    for u in order:
        if u >= 0:
            for v in tree[u]:
                rep[v, u] = u
        else:
            first, second = tree[u][:2]
            for v in tree[u]:
                rep[v, u] = rep[u, first if v != first else second]
    return rep


class Scan:
    def __init__(self, oracle):
        self.oracle = oracle
        self.calls = 0
        self.contractions = 0

    def ask(self, x, a, b, c):
        assert len({x, a, b, c}) == 4
        self.calls += 1
        return self.oracle(x, a, b, c)

    def winner(self, x, u, neighbours, rep):
        def vote(triple):
            a, b, c = (rep[u, v] for v in triple)
            answer = self.ask(x, a, b, c)
            if answer is None:
                return None
            for v in triple:
                if frozenset((x, rep[u, v])) in answer:
                    return v
            raise ValueError("Expected a quartet split")

        candidates = list(neighbours)
        while len(candidates) > 3:
            triple = [candidates.pop() for _ in range(3)]
            retained = vote(triple)
            if retained is not None:
                candidates.append(retained)

        triple = candidates
        for v in neighbours:
            if len(triple) == 3:
                break
            if v not in triple:
                triple.append(v)
        i = vote(triple)
        if i is None:
            return None
        a = rep[u, i]
        b = rep[u, next(v for v in triple if v != i)]
        for v in neighbours:
            if v not in triple:
                c = rep[u, v]
                if self.ask(x, a, b, c) != split((x, a), (b, c)):
                    return None
        return i

    def insert(self, tree, x, k):
        before = self.calls
        rep = representatives(tree)
        arrow = {}
        for u, ns in tree.items():
            arrow[u] = ns[0] if u >= 0 else self.winner(x, u, ns, rep)
        assert 2 * (self.calls - before) <= 3 * (k - 2)

        strong = [(u, v) for u, v in arrow.items()
                  if v is not None and u < v and arrow[v] == u]
        zero = {u for u, v in arrow.items() if v is None}
        edges = [(u, v) for u in tree for v in tree[u] if u < v]
        weak = [(u, v) for u, v in edges if arrow[u] != v and arrow[v] != u]
        if any(u not in zero or v not in zero for u, v in weak):
            raise ValueError("Contradictory incident directions")
        center = 1 - k
        if strong:
            if zero or len(strong) > 1:
                raise ValueError("Inconsistent attachment")
            edges.remove(strong[0])
            edges.extend((u, center) for u in strong[0])
        else:
            if len(zero) != len(weak) + 1:
                raise ValueError("Inconsistent contraction")
            self.contractions += len(weak)
            edges = [(center if u in zero else u, center if v in zero else v)
                     for u, v in edges if u not in zero or v not in zero]
        edges.append((center, x))
        result = {}
        for u, v in edges:
            result.setdefault(u, []).append(v)
            result.setdefault(v, []).append(u)
        return result

    def reconstruct(self, taxa):
        labels = list(taxa)
        n = len(labels)
        if n < 2 or min(labels) < 0 or len(set(labels)) != n:
            raise ValueError("Expected distinct nonnegative taxon labels")
        r, s = labels[:2]
        tree = {r: [s], s: [r]}
        for k, x in enumerate(labels[2:], start=2):
            tree = self.insert(tree, x, k)
        assert self.calls <= budget(n)
        return tree


def distances(tree):
    """Compute all leaf distances in an unweighted adjacency tree."""
    result = {}
    for root in tree:
        if root < 0:
            continue
        todo = [(root, None, 0)]
        while todo:
            u, p, d = todo.pop()
            if u >= 0:
                result[root, u] = d
            todo.extend((v, u, d + 1) for v in tree[u] if v != p)
    return result


def entry(dist, a, b, c, d):
    return (dist[a, b] + dist[c, d] == dist[a, c] + dist[b, d]
            == dist[a, d] + dist[b, c])
