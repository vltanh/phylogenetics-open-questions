"""Exact laws of parsimony edge support under a finite tree Markov model.

Arithmetic uses fractions.Fraction. The input is an undirected tree with a
distinguished stochastic root. Edges may have asymmetric transition matrices
and asymmetric bounded integer parsimony costs. No Monte Carlo or likelihood
optimization is used. Internal degrees are at most three (root at most two).
"""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product


def normalize(vector, bound):
    offset = min(vector)
    return offset, tuple(min(bound + 1, x - offset) for x in vector)


def compatible_pairs(left, right, cost):
    """All endpoint pairs extendible to a global optimum, and extra score."""
    q = len(left)
    extra = min(left[a] + right[b] + cost[a][b]
                for a in range(q) for b in range(q))
    pairs = tuple((a, b) for a in range(q) for b in range(q)
                  if left[a] + right[b] + cost[a][b] == extra)
    return extra, pairs


class ExactTree:
    def __init__(self, edges, root, prior, transitions, costs=None):
        self.edges = tuple(edges)  # directed away from the stochastic root
        self.root = root
        self.q = len(prior)
        self.prior = tuple(map(F, prior))
        self.p = {e: tuple(tuple(map(F, row)) for row in transitions[e])
                  for e in self.edges}
        q = self.q
        default = tuple(tuple(int(a != b) for b in range(q)) for a in range(q))
        self.c = {e: tuple(tuple(row) for row in (costs[e] if costs else default))
                  for e in self.edges}
        self.bound = max((x for mat in self.c.values() for row in mat for x in row),
                         default=0)
        assert all(isinstance(x, int) and x >= 0
                   for mat in self.c.values() for row in mat for x in row)
        self.adj = defaultdict(list)
        children = defaultdict(list)
        for u, v in self.edges:
            self.adj[u].append(v)
            self.adj[v].append(u)
            children[u].append(v)
        self.vertices = tuple(sorted(self.adj)) if self.edges else (root,)
        self.leaves = tuple(v for v in self.vertices if not children[v])
        assert len(self.edges) == len(self.vertices) - 1
        assert sum(self.prior) == 1 and all(p >= 0 for p in self.prior)
        assert all(sum(row) == 1 and all(p >= 0 for p in row)
                   for mat in self.p.values() for row in mat)
        assert not self.edges or len(self.adj[root]) == 2
        assert all(len(self.adj[v]) <= 3 for v in self.vertices)

    def matrix(self, tables, u, v):
        if (u, v) in tables:
            return tables[u, v]
        m = tables[v, u]
        return tuple(tuple(m[b][a] for b in range(self.q)) for a in range(self.q))

    @lru_cache(None)
    def side(self, u, blocked, keep_score=True):
        """(true boundary state, minimum score, capped profile) -> mass.

        Original orientation is respected by transposing factors, never by
        pretending that reverse factors are row-stochastic. The root prior
        occurs exactly once, in whichever component contains the root.
        """
        children = [v for v in self.adj[u] if v != blocked]
        assert len(children) <= 2
        choices = [tuple(self.side(v, u, keep_score).items()) for v in children]
        answer = defaultdict(F)
        q, B = self.q, self.bound
        for a in range(q):
            node_weight = self.prior[a] if u == self.root else F(1)
            local = [int(x != a) * (B + 1) if u in self.leaves else 0
                     for x in range(q)]
            for selected in product(*choices):
                mass, offset = node_weight, 0
                vector = local[:]
                for v, ((b, k, delta), child_mass) in zip(children, selected):
                    p = self.matrix(self.p, u, v)
                    c = self.matrix(self.c, u, v)
                    mass *= p[a][b] * child_mass
                    offset += k
                    for x in range(q):
                        vector[x] += min(delta[y] + c[x][y] for y in range(q))
                m, delta = normalize(vector, B)
                score = offset + m if keep_score else 0
                answer[a, score, delta] += mass
        return {key: mass for key, mass in answer.items() if mass}

    def edge_law(self, edge, keep_score=True):
        """Joint law (actual endpoint states, optimum score, full pair support)."""
        u, v = edge
        assert edge in self.edges
        answer = defaultdict(F)
        for (a, k, d), mass_l in self.side(u, v, keep_score).items():
            for (b, ell, e), mass_r in self.side(v, u, keep_score).items():
                extra, pairs = compatible_pairs(d, e, self.c[edge])
                score = k + ell + extra if keep_score else 0
                answer[a, b, score, pairs] += mass_l * self.p[edge][a][b] * mass_r
        assert sum(answer.values()) == 1
        return {key: mass for key, mass in answer.items() if mass}

    def edge_report(self, edge):
        law = self.edge_law(edge, keep_score=False)
        metrics = defaultdict(F)
        for (a, b, _, pairs), mass in law.items():
            true_change = a != b
            changes = {x != y for x, y in pairs}
            metrics["possible_endpoint_correct"] += mass * ((a, b) in pairs)
            metrics["forced_endpoint_correct"] += mass * (pairs == ((a, b),))
            metrics["possible_change_correct"] += mass * (true_change in changes)
            metrics["forced_change_correct"] += mass * (changes == {true_change})
            metrics["forced_change"] += mass * (changes == {True})
            metrics["forced_no_change"] += mass * (changes == {False})
            metrics["ambiguous_change"] += mass * (len(changes) == 2)
        return dict(metrics)

    def enumeration_law(self, edge, keep_score=True):
        """Independent exponential oracle: enumerate all data and reconstructions."""
        q, vertices, leaves = self.q, self.vertices, set(self.leaves)
        internal = [v for v in vertices if v not in leaves]
        u, v = edge
        per_data = {}
        for values in product(range(q), repeat=len(leaves)):
            observed = dict(zip(sorted(leaves), values))
            best, pairs = None, set()
            for iv in product(range(q), repeat=len(internal)):
                rec = observed | dict(zip(internal, iv))
                score = sum(self.c[x, y][rec[x]][rec[y]] for x, y in self.edges)
                if best is None or score < best:
                    best, pairs = score, {(rec[u], rec[v])}
                elif score == best:
                    pairs.add((rec[u], rec[v]))
            per_data[values] = best if keep_score else 0, tuple(sorted(pairs))
        law = defaultdict(F)
        for tv in product(range(q), repeat=len(vertices)):
            true = dict(zip(vertices, tv))
            mass = self.prior[true[self.root]]
            for x, y in self.edges:
                mass *= self.p[x, y][true[x]][true[y]]
            key = tuple(true[x] for x in sorted(leaves))
            score, pairs = per_data[key]
            law[true[u], true[v], score, pairs] += mass
        return {key: mass for key, mass in law.items() if mass}
