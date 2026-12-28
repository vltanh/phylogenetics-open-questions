"""Reference implementation of adaptive blob-tree reconstruction.

The oracle returns a quarnet split as a frozenset of two frozensets, or None.
The implementation uses only this oracle, never the underlying network.
Node labels are integers; taxa are nonnegative and internal nodes negative.
"""

def split(a, b):
    return frozenset((frozenset(a), frozenset(b)))


def component(tree, start, blocked):
    seen, todo = {start}, [start]
    while todo:
        u = todo.pop()
        for v in tree[u]:
            if (u == start and v == blocked) or v in seen:
                continue
            seen.add(v)
            todo.append(v)
    return seen


def taxon_side(tree, start, blocked):
    return {v for v in component(tree, start, blocked) if v >= 0}


def tree_splits(tree):
    taxa = {v for v in tree if v >= 0}
    result = set()
    for u in tree:
        for v in tree[u]:
            if u < v:
                a = taxon_side(tree, u, v)
                if len(a) >= 2 and len(taxa - a) >= 2:
                    result.add(split(a, taxa - a))
    return result


def centroid(tree, region):
    # Linear postorder computation, weighted by active taxon leaves.
    root = next(iter(region))
    parent, order = {root: None}, [root]
    for u in order:
        for v in tree[u]:
            if v in region and v != parent[u]:
                parent[v] = u
                order.append(v)
    size = {u: int(u >= 0) for u in region}
    for u in reversed(order):
        if parent[u] is not None:
            size[parent[u]] += size[u]
    total = sum(u >= 0 for u in region)
    for u in order:
        parts = [total - size[u]]
        parts.extend(size[v] for v in tree[u] if v in region and parent.get(v) == u)
        if 2 * max(parts) <= total:
            return u
    raise AssertionError("A nonempty finite tree has a centroid")


class Reconstructor:
    def __init__(self, oracle):
        self.oracle = oracle
        self.calls = 0
        self.contractions = 0
        self.rounds = 0
        self.next_internal = -1

    def ask(self, a, b, c, d):
        assert len({a, b, c, d}) == 4
        self.calls += 1
        return self.oracle(a, b, c, d)

    def fixed_side(self, tree, a, x, taxa=None):
        """Does the old side A remain separated after inserting x?

        This is Frohn et al. Theorem 2 with the complete side as the
        distinguishing set. It requires at most |A|-1 oracle calls.
        """
        if len(a) == 1:
            return True
        if taxa is None:
            taxa = [v for v in tree if v >= 0]
        # At most |A|+1 membership tests, avoiding a scan of the whole
        # complement for every incident branch during weak-stem expansion.
        p, q = next(v for v in taxa if v not in a), next(iter(a))
        for r in a:
            if r == q:
                continue
            if self.ask(p, x, q, r) != split((p, x), (q, r)):
                return False
        return True

    def classify(self, tree, pivot, neighbour, x):
        a = taxon_side(tree, neighbour, pivot)
        all_taxa = {v for v in tree if v >= 0}
        a_stays = self.fixed_side(tree, a, x, all_taxa)
        b_stays = self.fixed_side(tree, all_taxa - a, x, all_taxa)
        if a_stays and b_stays:
            return "strong"
        if not a_stays and not b_stays:
            return "weak"
        return "toward" if a_stays else "away"

    def reduce_branches(self, tree, pivot, x):
        representatives = {u: min(taxon_side(tree, u, pivot)) for u in tree[pivot]}
        candidates = list(tree[pivot])
        while len(candidates) > 2:
            a, b, c = candidates[-3:]
            del candidates[-3:]
            answer = self.ask(x, representatives[a], representatives[b], representatives[c])
            if answer is not None:
                mate = next(iter(next(p for p in answer if x in p) - {x}))
                kept = next(u for u in (a, b, c) if representatives[u] == mate)
                candidates.append(kept)
        return candidates

    def locate(self, tree, x):
        # Each boundary component excluded by an inward-pointing cut is
        # represented by one of its original taxa. Persistent cuts make these
        # representatives exact substitutes in every subsequent side test.
        active = {u: set(vs) for u, vs in tree.items()}
        while True:
            self.rounds += 1
            pivot = centroid(active, set(active))
            branch = None
            for u in self.reduce_branches(active, pivot, x):
                kind = self.classify(active, pivot, u, x)
                if kind == "strong":
                    assert u in tree[pivot], "A boundary edge cannot be strong"
                    return "strong", (pivot, u)
                if kind == "away":
                    branch = u
                    break
            if branch is None:
                return "vertex", pivot
            region = component(active, branch, pivot)
            outside = {u for u in active if u >= 0 and u not in region}
            representative = min(outside)
            old_size = sum(u >= 0 for u in active)
            reduced = {u: active[u] & region for u in region}
            reduced[branch].add(representative)
            reduced[representative] = {branch}
            new_size = sum(u >= 0 for u in reduced)
            assert old_size >= 4
            assert 2 * new_size <= old_size + 2
            assert 4 * new_size <= 3 * old_size
            active = reduced

    def weak_component(self, tree, pivot, x):
        seen, todo = {pivot}, [pivot]
        taxa = [v for v in tree if v >= 0]
        while todo:
            u = todo.pop()
            for v in tree[u]:
                if v not in seen:
                    a = taxon_side(tree, v, u)
                    if not self.fixed_side(tree, a, x, taxa):
                        seen.add(v)
                        todo.append(v)
        return seen

    def insert(self, tree, x):
        kind, location = self.locate(tree, x)
        if kind == "strong":
            u, v = location
            w = self.next_internal
            self.next_internal -= 1
            tree[u].remove(v)
            tree[v].remove(u)
            tree[u].add(w)
            tree[v].add(w)
            tree[w] = {u, v, x}
            tree[x] = {w}
        else:
            vertices = self.weak_component(tree, location, x)
            self.contractions += len(vertices) - 1
            # Inspect each stem incidence once. Each outside vertex has one
            # neighbour in the connected stem because the graph is a tree.
            # Avoid scanning the entire contracted set at every boundary.
            boundary = [(u, v) for u in vertices for v in tree[u]
                        if v not in vertices]
            outside = {v for _, v in boundary}
            centre = location
            for u, v in boundary:
                tree[v].remove(u)
                tree[v].add(centre)
            for u in vertices:
                del tree[u]
            tree[centre] = outside | {x}
            tree[x] = {centre}

    def reconstruct(self, taxa):
        taxa = list(taxa)
        assert len(taxa) >= 2 and len(set(taxa)) == len(taxa)
        tree = {taxa[0]: {taxa[1]}, taxa[1]: {taxa[0]}}
        for x in taxa[2:]:
            self.insert(tree, x)
        return tree
