"""Finite hardwired LCA checks for the phylogenetic networks of Ebert and Hellmuth.

Labels are distinct integers. A row is a pair of unordered pairs, each encoded
as a tuple of two labels. A repeated endpoint denotes a singleton.
"""

from itertools import combinations

from ordinal_layers import Dag


def minima(dag, pair):
    """All minimal common ancestors in a rooted directed acyclic graph."""
    x, y = pair
    common = {u for u, tips in dag.down.items() if x in tips and y in tips}
    return tuple(u for u in dag.order if u in common and not (set(dag.graph[u]) & common))


def phylogenetic(dag):
    return all(len(children) != 1 or len(dag.parents[v]) >= 2
               for v, children in dag.graph.items())


class Problem:
    def __init__(self, labels, required, forbidden, mode='strict'):
        self.labels = tuple(labels)
        if (not self.labels or len(set(self.labels)) != len(self.labels)
                or not all(type(x) is int for x in self.labels)):
            raise ValueError('nonempty distinct integer labels required')
        if mode not in ('strict', 'weak', 'defined'):
            raise ValueError('unknown forbidden mode')
        self.mode = mode

        def ordered(pair):
            x, y = pair
            if x not in self.labels or y not in self.labels:
                raise ValueError('pair outside label set')
            return min(x, y), max(x, y)

        self.required = {(ordered(p), ordered(q)) for p, q in required}
        self.forbidden = {(ordered(p), ordered(q)) for p, q in forbidden}
        self.support = {p for row in self.required | self.forbidden for p in row}
        self.limit = 1 + len(self.labels) + 2 * len(self.support)
        closure = set(self.required)
        for k in self.support:
            closure.update({(p, q) for p, b in closure if b == k
                            for a, q in closure if a == k})
        self.reversible = {(p, q) for p, q in self.required if (q, p) in closure}

    def accepts(self, dag):
        """Check the literal comparisons, allowing any rooted shape."""
        if {u for u, cs in dag.graph.items() if not cs} != set(self.labels):
            return False
        minimal = {p: minima(dag, p) for p in self.support}
        lca = {p: nodes[0] for p, nodes in minimal.items() if len(nodes) == 1}
        for p, q in self.required:
            if p not in lca or q not in lca:
                return False
            a, b = lca[p], lca[q]
            if a not in dag.down[b] or (a == b) != ((p, q) in self.reversible):
                return False
        for p, q in self.forbidden:
            if p not in lca or q not in lca:
                if self.mode == 'defined':
                    return False
                continue
            a, b = lca[p], lca[q]
            if a in dag.down[b] and (a != b or self.mode == 'weak'):
                return False
        return True

    def compact(self, dag):
        """Keep witnesses of uniqueness or ambiguity and all strict comparabilities."""
        if not self.accepts(dag):
            raise ValueError('input must be a realization')
        keep = set(self.labels)
        if len(keep) > 1:
            keep.add(dag.root)
        for p in self.support:
            keep.update(minima(dag, p)[:2])
        return Dag({u: sorted((dag.down[u] & keep) - {u}) for u in keep})

    def within(self, budget):
        """Return a witness for the budget if one exists. Intended for small instances."""
        if type(budget) is not int or budget < 0:
            raise ValueError('budget must be a nonnegative integer')
        k = min(budget, self.limit ** 2)
        for dag in _networks(self.labels, k):
            if self.accepts(dag):
                return dag
        return None

    def optimum(self):
        """Exact finite search. The worst-case space of candidate networks is large."""
        for k in range(self.limit ** 2 + 1):
            witness = self.within(k)
            if witness is not None:
                return k, witness
        return None


def _networks(labels, budget):
    """Enumerate rooted phylogenetic DAGs up to topological renumbering."""
    t = len(labels)
    if t == 1:
        yield Dag({labels[0]: []})
        return
    # Put internal vertices in topological order, followed by the labeled leaves.
    for count in range(1, t + 2 * budget):
        first = min(labels) - count
        names = tuple(range(first, first + count)) + labels
        children = [[] for _ in names]
        demand = [2] * count

        def visit(j, spare):
            need = sum(max(0, d - len(cs)) for d, cs in zip(demand[:min(j, count)], children))
            if need > len(names) - j + spare:
                return
            if j == len(names):
                if not need:
                    yield Dag({v: list(cs) for v, cs in zip(names, children)})
                return
            limit = min(j, count)
            for size in range(1, min(limit, spare + 1) + 1):
                if j < count:
                    demand[j] = 2 if size == 1 else 1
                for parents in combinations(range(limit), size):
                    for v in parents:
                        children[v].append(names[j])
                    yield from visit(j + 1, spare - size + 1)
                    for v in parents:
                        children[v].pop()

        yield from visit(1, budget)
