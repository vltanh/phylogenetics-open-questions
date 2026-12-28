"""Exact first-coalescence enumeration on literal conditional parental trees.

This code does not call the path-product CF formula or the certificate's
recurrences. On an edge with r unresolved sampled lineages, no coalescence
has probability z**choose(r,2), and each possible first pair is equiprobable.
The first pair fixes the unrooted quartet. Disjoint resolved child subtrees
can only yield complementary pairs and hence the same quartet.
"""
from fractions import Fraction as F
from itertools import combinations, product


def parent_tree_cf(z, quartet, side):
    m = len(z) + 1
    q = tuple(quartet)
    selected = set(q)
    # Cycle-path vertices are negative; taxon 0 is the hybrid leaf.
    vertices = [-(i + 1) for i in range(m)]
    adj = {v: [] for v in vertices}
    for i in range(m - 1):
        adj[vertices[i]].append((vertices[i + 1], z[i]))
        adj[vertices[i + 1]].append((vertices[i], z[i]))
    for i, v in enumerate(vertices):
        taxon = i + 1
        adj[v].append((taxon, F(1)))
        adj[taxon] = [(v, F(1))]
    parent = vertices[0 if side == 0 else m - 1]
    adj[parent].append((0, F(1)))
    adj[0] = [(parent, F(1))]

    def split(pair):
        side_with_first = set(pair) if q[0] in pair else selected - set(pair)
        partner = next(x for x in side_with_first if x != q[0])
        return q.index(partner) - 1

    def join(A, B):
        out = {}
        for (s, p), (t, r) in product(A.items(), B.items()):
            if s is not None and t is not None:
                assert s == t, "disjoint resolved pairs must be complementary"
            u = s if s is not None else t
            out[u] = out.get(u, F(0)) + p * r
        return out

    def edge(states, leaves, survival):
        states = dict(states)
        mass = states.get(None, F(0))
        r = len(leaves)
        if mass and r >= 2:
            pairs = list(combinations(sorted(leaves), 2))
            no = survival ** len(pairs)
            states[None] = mass * no
            for pair in pairs:
                s = split(pair)
                states[s] = states.get(s, F(0)) + mass * (1 - no) / len(pairs)
        return states

    def walk(v, prev, survival):
        if v >= 0:
            return ({None: F(1)}, {v} & selected)
        leaves, states = set(), {None: F(1)}
        for w, zedge in adj[v]:
            if w == prev:
                continue
            child_states, child_leaves = walk(w, v, zedge)
            states = join(states, child_states)
            leaves |= child_leaves
        return edge(states, leaves, survival), leaves

    # A trivalent root can be resolved by a zero-length edge without changing
    # the law. The above-root population has infinite length (survival 0).
    states, leaves = walk(vertices[m // 2], None, F(0))
    assert leaves == selected and not states.get(None, 0)
    answer = tuple(states.get(i, F(0)) for i in range(3))
    assert sum(answer) == 1
    return answer


def network_cf(g, z, quartet):
    a = parent_tree_cf(z, quartet, 0)
    b = parent_tree_cf(z, quartet, 1)
    return tuple(g * x + (1 - g) * y for x, y in zip(a, b))
