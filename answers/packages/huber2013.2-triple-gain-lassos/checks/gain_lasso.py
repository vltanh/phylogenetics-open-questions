"""Exact algorithms for sparse three-taxon equidistant lassos.

Rows are (lower, upper, coefficient). Ordinary rooted triples use coefficient 2,
including a self-loop for an unresolved triple. Fractions keep all certificates
exact. Generic nonzero coefficients are supported as well.
"""
from collections import deque
from fractions import Fraction as Q


def analyze(vertices, rows, values=None):
    vertices = tuple(vertices)
    rows = [(u, v, Q(c)) for u, v, c in rows]
    adj = {v: [] for v in vertices}
    for i, (u, v, c) in enumerate(rows):
        if not c:
            raise ValueError('row coefficient must be nonzero')
        adj[u].append((v, i, False))
        adj[v].append((u, i, True))
    root, parent, depth, scale, offset, parent_row = {}, {}, {}, {}, {}, {}
    vals = None if values is None else tuple(map(Q, values))
    if vals is not None and len(vals) != len(rows):
        raise ValueError('one value per observation is required')
    roots = []
    for r in vertices:
        if r in root:
            continue
        roots.append(r)
        root[r], parent[r], depth[r], scale[r], offset[r] = r, r, 0, Q(1), Q(0)
        queue = deque([r])
        while queue:
            x = queue.popleft()
            for y, i, forward in adj[x]:
                if y in root:
                    continue
                c = rows[i][2]
                d = Q(0) if vals is None else vals[i]
                # forward means x is the upper endpoint. Then h(y)=d-c*h(x).
                a, b = (-c, d) if forward else (-1/c, d/c)
                root[y], parent[y], depth[y] = r, x, depth[x] + 1
                scale[y], offset[y] = a*scale[x], a*offset[x] + b
                parent_row[y] = i
                queue.append(y)
    residual, rhs, witness = [], [], {}
    root_value = {}
    consistent = True
    for i, (u, v, c) in enumerate(rows):
        assert root[u] == root[v]
        a = scale[u] + c*scale[v]
        b = (Q(0) if vals is None else vals[i]) - offset[u] - c*offset[v]
        residual.append(a)
        rhs.append(b)
        r = root[u]
        if a:
            witness.setdefault(r, i)
            if vals is not None:
                t = b/a
                if r in root_value and root_value[r] != t:
                    consistent = False
                root_value[r] = t
        elif vals is not None and b:
            consistent = False
    free = [r for r in roots if r not in witness]
    heights = None
    if vals is not None and consistent and not free:
        heights = {v: scale[v]*root_value[root[v]] + offset[v] for v in vertices}
    return dict(root=root, parent=parent, depth=depth, scale=scale, offset=offset,
                parent_row=parent_row, residual=residual, rhs=rhs, witness=witness,
                free_roots=free, nullity=len(free), rank=len(vertices)-len(free),
                injective=not free, consistent=consistent, heights=heights)


def validate_certificate(vertices, rows, result):
    """Check precisely the hypotheses of TripleGain.Forest in the Lean library."""
    r, p, d, a = (result[k] for k in ('root', 'parent', 'depth', 'scale'))
    for v in vertices:
        assert r[r[v]] == r[v] and r[p[v]] == r[v]
        assert a[r[v]] == 1 and a[v] != 0
        if v != r[v]:
            assert d[p[v]] < d[v]
            u, w, c = rows[result['parent_row'][v]]
            assert (u == v and w == p[v]) or (u == p[v] and w == v)
            assert a[u] + Q(c)*a[w] == 0
    for u, v, _ in rows:
        assert r[u] == r[v]


class GainDSU:
    """Multiplicative potentials and whether each component has full rank."""
    def __init__(self, vertices):
        self.parent = {v: v for v in vertices}
        self.size = {v: 1 for v in vertices}
        self.scale = {v: Q(1) for v in vertices}
        self.full = {v: False for v in vertices}

    def find(self, v):
        p = self.parent[v]
        if p == v:
            return v, Q(1)
        r, b = self.find(p)
        self.scale[v] *= b
        self.parent[v] = r
        return r, self.scale[v]

    def add_if_independent(self, row):
        u, v, c = row
        c = Q(c)
        if not c:
            raise ValueError('row coefficient must be nonzero')
        r, a = self.find(u)
        s, b = self.find(v)
        if r == s:
            if self.full[r] or a + c*b == 0:
                return False
            self.full[r] = True
            return True
        if self.full[r] and self.full[s]:
            return False
        # z(r) = ratio*z(s) is precisely the new homogeneous equation.
        ratio = -c*b/a
        if self.size[r] > self.size[s]:
            r, s, ratio = s, r, 1/ratio
        self.parent[r], self.scale[r] = s, ratio
        self.size[s] += self.size[r]
        self.full[s] = self.full[s] or self.full[r]
        return True


def minimum_weight_basis(vertices, rows, costs=None):
    """Standard linear-matroid greedy using exact gain union-find.

    With nonnegative costs, a full-rank result is also a minimum-cost lasso.
    With arbitrary signed costs, this is a minimum-weight basis only.
    """
    costs = [Q(1)]*len(rows) if costs is None else list(map(Q, costs))
    if len(costs) != len(rows):
        raise ValueError('one cost per observation is required')
    state = GainDSU(vertices)
    selected = []
    for i in sorted(range(len(rows)), key=lambda j: (costs[j], j)):
        if state.add_if_independent(rows[i]):
            selected.append(i)
    return selected


class RootedTree:
    """Nested tuples are internal vertices; every other hashable item is a leaf.

    Euler-tour RMQ supplies constant-time LCA queries after O(n log n) setup.
    Multifurcations are allowed; unary internal nodes are rejected.
    """
    def __init__(self, nested):
        self.children, self.parent, self.leaf, self.clade = {}, {}, {}, {}
        self.euler, self.euler_depth, self.first = [], [], {}
        def build(t, parent=None, depth=0):
            v = len(self.children)
            self.children[v] = []
            if parent is not None:
                self.parent[v] = parent
            self.first[v] = len(self.euler)
            self.euler.append(v)
            self.euler_depth.append(depth)
            if isinstance(t, tuple):
                if len(t) < 2:
                    raise ValueError('every internal vertex needs at least two children')
                for child in t:
                    w = build(child, v, depth+1)
                    self.children[v].append(w)
                    self.euler.append(v)
                    self.euler_depth.append(depth)
                self.clade[v] = frozenset().union(*(self.clade[w] for w in self.children[v]))
            else:
                if t in self.leaf:
                    raise ValueError('duplicate leaf')
                self.leaf[t] = v
                self.clade[v] = frozenset([t])
            return v
        self.root = build(nested)
        self.internal = tuple(v for v in self.children if self.children[v])
        self.position = {v: j for j, v in enumerate(self.internal)}
        self.rmq = [list(range(len(self.euler)))]
        length = 2
        while length <= len(self.euler):
            prev = self.rmq[-1]
            half = length//2
            self.rmq.append([min(prev[i], prev[i+half], key=self.euler_depth.__getitem__)
                             for i in range(len(self.euler)-length+1)])
            length *= 2

    def lca(self, x, y):
        i, j = sorted((self.first[self.leaf[x]], self.first[self.leaf[y]]))
        k = (j-i+1).bit_length()-1
        p, q = self.rmq[k][i], self.rmq[k][j-(1 << k)+1]
        return self.euler[min(p, q, key=self.euler_depth.__getitem__)]

    def triple_row(self, triple):
        x, y, z = triple
        a, b, c = self.lca(x, y), self.lca(x, z), self.lca(y, z)
        if a == b:
            return c, a, Q(2)
        if a == c:
            return b, a, Q(2)
        assert b == c
        return a, b, Q(2)

    def subtree_weight(self, leaves, heights):
        """Independent cut-edge computation of the actual induced subtree length."""
        leaves = frozenset(leaves)
        def h(v):
            return Q(heights[v]) if self.children[v] else Q(0)
        return sum((h(p)-h(v) for v, p in self.parent.items()
                    if 0 < len(leaves & self.clade[v]) < len(leaves)), Q(0))

    def weight_row(self, leaves):
        row = [Q(0)]*len(self.internal)
        leaves = frozenset(leaves)
        for v, p in self.parent.items():
            if 0 < len(leaves & self.clade[v]) < len(leaves):
                row[self.position[p]] += 1
                if self.children[v]:
                    row[self.position[v]] -= 1
        return row

    def admissible_heights(self, heights):
        """Nonnegative pendant edges and strictly positive interior edges."""
        if set(heights) != set(self.internal):
            return False
        for v, p in self.parent.items():
            parent_height = Q(heights[p])
            if self.children[v]:
                if parent_height <= Q(heights[v]):
                    return False
            elif parent_height < 0:
                return False
        return True


def fit_triples(tree, triples, values):
    """Recover/check a unique proper weighting on the supplied topology.

    A free family is returned in certificate form; its height inequalities are
    not solved here. Inconsistent or non-proper unique fits are reported.
    """
    rows = [tree.triple_row(a) for a in triples]
    result = analyze(tree.internal, rows, values)
    result['proper_equidistant'] = (None if result['heights'] is None
                                   else tree.admissible_heights(result['heights']))
    return result
