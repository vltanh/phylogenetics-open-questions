#!/usr/bin/env python3
"""Exact sparse-column intensity for a finite single-origin indel model.

All calculations use Fraction. This is a reference algorithm, not a MAPLE patch.
An absent leaf is an observed deletion, not missing data. A fixed tree and its
parameters are preprocessed once; every query gives a nonempty mapping from
leaf node IDs to observed alphabet states. Unlisted leaves are observed absent.
"""
from dataclasses import dataclass
from fractions import Fraction as F


def zero(d):
    return (F(0),) * d


def ident(d):
    return tuple(tuple(F(i == j) for j in range(d)) for i in range(d))


def mv(a, x):
    return tuple(sum((v * z for v, z in zip(row, x)), F(0)) for row in a)


def vm(x, a):
    return tuple(sum((x[i] * a[i][j] for i in range(len(x))), F(0))
                 for j in range(len(x)))


def mm(a, b):
    d = len(a)
    return tuple(tuple(sum((a[i][k] * b[k][j] for k in range(d)), F(0))
                       for j in range(d)) for i in range(d))


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def had(x, y):
    return tuple(a * b for a, b in zip(x, y))


def dot(x, y):
    return sum((a * b for a, b in zip(x, y)), F(0))


def diag_left(x, a):
    return tuple(tuple(x[i] * v for v in row) for i, row in enumerate(a))


@dataclass(frozen=True)
class Node:
    birth: tuple
    children: tuple = ()
    # K belongs to the incoming edge; the root has K=None.
    K: tuple | None = None


class SparseIndel:
    def __init__(self, nodes, root):
        self.nodes, self.root = dict(nodes), root
        self.d = len(nodes[root].birth)
        self.I = ident(self.d)
        self.parent, self.depth, self.tin, self.tout = {}, {}, {}, {}
        self.order, self.leaves = [], []
        tick = 0

        def visit(v, p, depth):
            nonlocal tick
            if v in self.parent:
                raise ValueError("The input must be a rooted tree.")
            self.parent[v], self.depth[v], self.tin[v] = p, depth, tick
            tick += 1
            self.order.append(v)
            node = self.nodes[v]
            if len(node.birth) != self.d or any(a < 0 for a in node.birth):
                raise ValueError("Birth rows must have d nonnegative entries.")
            if len(node.children) not in (0, 2):
                raise ValueError("Use a rooted binary tree (zero-length edges allowed).")
            if not node.children:
                self.leaves.append(v)
            for c in node.children:
                k = self.nodes[c].K
                if k is None or len(k) != self.d or any(len(r) != self.d for r in k):
                    raise ValueError("Each nonroot edge needs a d by d kernel.")
                if any(a < 0 for r in k for a in r) or any(sum(r) > 1 for r in k):
                    raise ValueError("Edge kernels must be substochastic.")
                visit(c, v, depth + 1)
            self.tout[v] = tick

        visit(root, root, 0)
        self.leafset = set(self.leaves)
        if set(self.order) != set(self.nodes):
            raise ValueError("All nodes must belong to the root component.")
        self.gap, self.h, self.delta = {}, {}, {}
        for v in reversed(self.order):
            cs = self.nodes[v].children
            if not cs:
                self.gap[v] = zero(self.d)
            else:
                self.gap[v] = had(self.h[cs[0]], self.h[cs[1]])
            if v != root:
                k = self.nodes[v].K
                self.delta[v] = tuple(1 - sum(r) for r in k)
                self.h[v] = add(self.delta[v], mv(k, self.gap[v]))

        self.B, self.A = {root: nodes[root].birth}, {root: self.I}
        for p in self.order:
            cs = self.nodes[p].children
            for c in cs:
                sibling = cs[1] if c == cs[0] else cs[0]
                self.A[c] = diag_left(self.h[sibling], self.nodes[c].K)
                self.B[c] = add(self.nodes[c].birth, vm(self.B[p], self.A[c]))

        # up[v][j] is the ancestor 2^j edges above v. prod[v][j]
        # multiplies A matrices in top-to-bottom order on that path.
        self.levels = max(1, len(nodes).bit_length())
        self.up, self.prod = {}, {}
        for v in self.order:
            self.up[v], self.prod[v] = [self.parent[v]], [self.A[v]]
            for j in range(1, self.levels):
                mid = self.up[v][j - 1]
                self.up[v].append(self.up[mid][j - 1])
                self.prod[v].append(mm(self.prod[mid][j - 1], self.prod[v][j - 1]))
        self.visible_intensity = sum(
            (dot(self.nodes[v].birth, tuple(1 - x for x in self.gap[v]))
             for v in self.order), F(0))
        self.query_matrix_products = 0

    def ancestor(self, u, v):
        return self.tin[u] <= self.tin[v] < self.tout[u]

    def lift(self, v, distance):
        for j in range(self.levels):
            if distance & (1 << j):
                v = self.up[v][j]
        return v

    def lca(self, u, v):
        if self.ancestor(u, v):
            return u
        if self.ancestor(v, u):
            return v
        for j in reversed(range(self.levels)):
            if not self.ancestor(self.up[u][j], v):
                u = self.up[u][j]
        return self.parent[u]

    def path_product(self, u, v):
        """A-product on the directed path u->v, excluding u's incoming edge."""
        if not self.ancestor(u, v):
            raise ValueError("Expected an ancestor path.")
        distance = self.depth[v] - self.depth[u]
        ans = self.I
        for j in range(self.levels):
            if distance & (1 << j):
                ans = mm(self.prod[v][j], ans)
                self.query_matrix_products += 1
                v = self.up[v][j]
        assert v == u
        return ans

    def virtual_transfer(self, u, v):
        # At the virtual branching node u, both child directions are active:
        # the first edge must NOT include its sibling's all-gap factor.
        c = self.lift(v, self.depth[v] - self.depth[u] - 1)
        ans = mm(self.nodes[c].K, self.path_product(c, v))
        self.query_matrix_products += 1
        return ans

    def query(self, observed):
        if not observed or any(v not in self.leafset for v in observed):
            raise ValueError("Supply a nonempty mapping of leaves to states.")
        if any(not 0 <= state < self.d for state in observed.values()):
            raise ValueError("Alphabet state out of range.")
        self.query_matrix_products = 0
        support = sorted(observed, key=self.tin.get)
        vertices = set(support)
        vertices.update(self.lca(a, b) for a, b in zip(support, support[1:]))
        vertices = sorted(vertices, key=self.tin.get)
        children = {v: [] for v in vertices}
        stack = []
        for v in vertices:
            while stack and not self.ancestor(stack[-1], v):
                stack.pop()
            if stack:
                children[stack[-1]].append(v)
            stack.append(v)
        f = {}
        for v in reversed(vertices):
            if not children[v]:
                f[v] = tuple(F(i == observed[v]) for i in range(self.d))
            else:
                assert len(children[v]) == 2
                a, b = children[v]
                f[v] = had(mv(self.virtual_transfer(v, a), f[a]),
                           mv(self.virtual_transfer(v, b), f[b]))
        assert len(vertices) == 2 * len(support) - 1
        return dot(self.B[vertices[0]], f[vertices[0]]), len(vertices)

    def dense(self, observed):
        """O(n) full-tree recurrence, independent of virtual-tree machinery."""
        f, mass, has = {}, {}, {}
        for v in reversed(self.order):
            cs = self.nodes[v].children
            if not cs:
                has[v] = v in observed
                f[v] = tuple(F(has[v] and i == observed[v])
                             for i in range(self.d))
                mass[v] = dot(self.nodes[v].birth, f[v])
            else:
                a, b = cs
                has[v] = has[a] or has[b]
                fa = mv(self.nodes[a].K, f[a])
                fb = mv(self.nodes[b].K, f[b])
                if not has[a]:
                    fa = add(fa, self.delta[a])
                if not has[b]:
                    fb = add(fb, self.delta[b])
                f[v] = had(fa, fb)
                mass[v] = (dot(self.nodes[v].birth, f[v])
                           + (mass[a] if not has[b] else 0)
                           + (mass[b] if not has[a] else 0))
        return mass[self.root]

    def origin_oracle(self, observed):
        """Explicitly sum every possible birth node; no B rows or contraction."""
        def likelihood(v):
            cs = self.nodes[v].children
            if not cs:
                return tuple(F(v in observed and i == observed[v])
                             for i in range(self.d))
            factors = []
            for c in cs:
                q = mv(self.nodes[c].K, likelihood(c))
                if not any(self.ancestor(c, s) for s in observed):
                    q = add(q, self.delta[c])
                factors.append(q)
            return had(*factors)

        return sum((dot(self.nodes[v].birth, likelihood(v))
                    for v in self.order
                    if all(self.ancestor(v, s) for s in observed)), F(0))
