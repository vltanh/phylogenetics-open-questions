"""Conflict-driven duplication/loss profiles for rooted tree-child networks.

The profile at duplication count d stores one minimum-loss witness.  It does
not enumerate all tied trees.  No external packages are required.
"""
from __future__ import annotations

from dataclasses import dataclass
from collections import Counter
from functools import lru_cache
from itertools import product


@dataclass
class Network:
    children: dict[int, tuple[int, ...]]
    labels: dict[int, str]

    def parents(self):
        p = {v: [] for v in self.children}
        for v, cs in self.children.items():
            for c in cs:
                p[c].append(v)
        return p

    def root(self):
        p = self.parents()
        return next(v for v in p if not p[v])

    def postorder(self):
        seen, out, active = set(), [], set()
        def visit(v):
            if v in seen:
                return
            assert v not in active, "directed cycle"
            active.add(v)
            for c in self.children[v]:
                visit(c)
            active.remove(v)
            seen.add(v)
            out.append(v)
        visit(self.root())
        assert seen == set(self.children), "unreachable vertex"
        return out

    def validate(self):
        ps = self.parents()
        root = self.root()
        assert sum(not p for p in ps.values()) == 1
        assert len(self.labels.values()) == len(set(self.labels.values()))
        for v, cs in self.children.items():
            i, o = len(ps[v]), len(cs)
            if v == root:
                assert o in (0, 2)
            elif o == 0:
                assert i == 1 and v in self.labels
            elif i == 2:
                assert o == 1
            else:
                assert (i, o) == (1, 2)
            if cs:
                assert any(len(ps[c]) == 1 for c in cs), "not tree-child"
            else:
                assert v in self.labels
        self.postorder()
        return self

    def reticulations(self):
        return [v for v, ps in self.parents().items() if len(ps) == 2]

    def remove_arc(self, edge):
        """Delete one incoming reticulation arc and suppress unary vertices."""
        a, b = edge
        cs = dict(self.children)
        assert b in cs[a] and len(self.parents()[b]) == 2
        cs[a] = tuple(x for x in cs[a] if x != b)
        while True:
            tmp = Network(cs, self.labels)
            ps = tmp.parents()
            unary = next((v for v in cs if len(cs[v]) == 1 and len(ps[v]) <= 1), None)
            if unary is None:
                break
            child, = cs[unary]
            if ps[unary]:
                p, = ps[unary]
                cs[p] = tuple(child if c == unary else c for c in cs[p])
            del cs[unary]
        out = Network(cs, {v: x for v, x in self.labels.items() if v in cs})
        out.validate()
        return out

    def switched_tree(self, choices):
        ps = self.parents()
        @lru_cache(None)
        def descend(v):
            if v in self.labels:
                return self.labels[v]
            cs = [c for c in self.children[v] if len(ps[c]) < 2 or choices[c] == v]
            assert cs, "tree-child switching has an unlabeled leaf"
            sub = [descend(c) for c in cs]
            return sub[0] if len(sub) == 1 else (sub[0], sub[1])
        return descend(self.root())

    def all_switchings(self):
        ps = self.parents()
        rs = self.reticulations()
        for bits in product((0, 1), repeat=len(rs)):
            ch = {r: ps[r][b] for r, b in zip(rs, bits)}
            yield ch, self.switched_tree(ch)


def gene_nodes(tree):
    nodes, labels = {}, {}
    def go(t):
        if isinstance(t, str):
            v = len(nodes)
            nodes[v] = ()
            labels[v] = t
            return v
        a, b = go(t[0]), go(t[1])
        v = len(nodes)
        nodes[v] = (a, b)
        return v
    root = go(tree)
    return nodes, labels, root


@dataclass(frozen=True)
class Witness:
    loss: int
    parts: tuple["Witness", ...] = ()
    local_uses: tuple[tuple[int, int], ...] = ()
    rule: str = "leaf"

    @property
    def uses(self):
        """Reconstruct a selected certificate; never called in DP arithmetic."""
        pending, seen, out = [self], set(), set()
        while pending:
            w = pending.pop()
            if id(w) in seen:
                continue
            seen.add(id(w))
            out.update(w.local_uses)
            pending.extend(w.parts)
        return frozenset(out)


def insert(table, d, w):
    old = table.get(d)
    if old is None or w.loss < old.loss:
        table[d] = w


def shifted(profile, *, loss=0, uses=(), prefix=None):
    out = {}
    for d, w in profile.items():
        out[d] = Witness(w.loss + loss, (w,), tuple(uses), "path")
    return out


def combine(out, left, right, *, dup, loss=0, uses=(), image=None, counters=None):
    for d1, w1 in left.items():
        for d2, w2 in right.items():
            if counters is not None:
                counters["convolution_pairs"] += 1
            insert(out, d1 + d2 + dup,
                   Witness(w1.loss + w2.loss + loss,
                           (w1, w2), tuple(uses), "duplication" if dup else "speciation"))


def relaxed_profile(gene, network, counters=None):
    """Minimum relaxed loss at EACH duplication count, with real LCA witnesses.

    F[g,s]: gene-root image is exactly the occurrence s.
    B[g,s]: gene-root image is below s; the entering lineage is already on
            its path, so only intermediate mandatory branch vertices count.
    P[g,s]: a proper descent from an image s; its first edge counts once.
    """
    gs, gl, gr = gene_nodes(gene)
    ns, ps = network.children, network.parents()
    order = network.postorder()
    F, B, P = {}, {}, {}

    def direct(s, c):
        return ((s, c),) if len(ps[c]) == 2 else ()

    def bypass(s, sibling):
        if len(ps[sibling]) != 2:
            return ()
        return tuple((p, sibling) for p in ps[sibling] if p != s)

    for g in gs:  # gene nodes are numbered in postorder
        for s in order:
            cs = ns[s]
            f = {}
            if g in gl:
                if network.labels.get(s) == gl[g]:
                    f[0] = Witness(0)
            elif len(cs) != 1:  # an LCA cannot be a unary reticulation copy
                a, b = gs[g]
                combine(f, F[a, s], F[b, s], dup=1, image=g, counters=counters)
                combine(f, F[a, s], P[b, s], dup=1, image=g, counters=counters)
                combine(f, P[a, s], F[b, s], dup=1, image=g, counters=counters)
                if len(cs) == 2:
                    x, y = cs
                    use = direct(s, x) + direct(s, y)
                    # Two first-edge units cancel the local speciation term -2.
                    combine(f, shifted(B[a, x], prefix=x), shifted(B[b, y], prefix=y),
                            dup=0, uses=use, image=g, counters=counters)
                    combine(f, shifted(B[a, y], prefix=y), shifted(B[b, x], prefix=x),
                            dup=0, uses=use, image=g, counters=counters)
            F[g, s] = f

            btab = dict(f)
            if len(cs) == 1:
                c, = cs
                for d, w in shifted(B[g, c], prefix=c).items():
                    insert(btab, d, w)
            elif len(cs) == 2:
                for c, sibling in ((cs[0], cs[1]), (cs[1], cs[0])):
                    # Type II versus III; direct and potential use certificates.
                    eta = int(len(ps[sibling]) != 2)
                    use = direct(s, c) + bypass(s, sibling)
                    for d, w in shifted(B[g, c], loss=eta, uses=use, prefix=c).items():
                        insert(btab, d, w)
            B[g, s] = btab

            ptab = {}
            if len(cs) == 2:
                for c in cs:
                    for d, w in shifted(B[g, c], loss=1, uses=direct(s, c), prefix=c).items():
                        insert(ptab, d, w)
            P[g, s] = ptab

    result = {}
    for s in order:
        for d, w in F[gr, s].items():
            insert(result, d, w)
    return result


def pareto(points):
    """Retain cost vectors undominated for strictly positive cost pairs.

    For nonnegative weights the result still contains an optimal
    representative, but need not contain every tied vector.
    """
    return {p for p in points if not any(q != p and q[0] <= p[0] and q[1] <= p[1] for q in points)}


def conflict(uses):
    groups = {}
    for a, b in uses:
        if b in groups and groups[b] != a:
            return (groups[b], b), (a, b)
        groups[b] = a
    return None


def exact_profile(gene, network, counters=None):
    """Return the exact D/L Pareto frontier, with an ordinary displayed tree.

    A state ends only when every nondominated relaxed vector has a regular
    witness. Otherwise one conflict is branched on and both children are
    solved. Fixed-D values above the Pareto frontier are not returned.
    """
    if counters is None:
        counters = Counter()
    counters["dp_calls"] += 1
    profile = relaxed_profile(gene, network, counters)
    frontier = pareto({(d, w.loss) for d, w in profile.items()})
    supports = {d: profile[d].uses for d, l in frontier}
    offending = next((conflict(supports[d]) for d, l in sorted(frontier)
                      if conflict(supports[d]) is not None), None)
    if offending is None:
        result = {}
        ps = network.parents()
        for d, l in frontier:
            use = dict((b, a) for a, b in supports[d])
            choices = {r: use.get(r, ps[r][0]) for r in network.reticulations()}
            tree = network.switched_tree(choices)
            result[d, l] = tree
        return result
    left = exact_profile(gene, network.remove_arc(offending[0]), counters)
    right = exact_profile(gene, network.remove_arc(offending[1]), counters)
    union = left | right
    keep = pareto(union)
    return {p: union[p] for p in keep}


def lcp(a, b):
    i = 0
    while i < min(len(a), len(b)) and a[i] == b[i]:
        i += 1
    return a[:i]


def tree_cost(gene, species):
    """Independent literal LCA loss, without the profile recurrence."""
    paths = {}
    def walk(t, p):
        if isinstance(t, str):
            assert t not in paths
            paths[t] = p
        else:
            walk(t[0], p + (0,))
            walk(t[1], p + (1,))
    walk(species, ())
    def solve(t):
        if isinstance(t, str):
            return paths[t], 0, 0
        p, d1, l1 = solve(t[0])
        q, d2, l2 = solve(t[1])
        a = lcp(p, q)
        dup = int(a == p or a == q)
        distance = len(p) + len(q) - 2 * len(a)
        loss = distance - 2 + 2 * dup
        assert loss >= 0
        return a, d1 + d2 + dup, l1 + l2 + loss
    _, d, l = solve(gene)
    return d, l


def enumeration_profile(gene, network):
    return pareto({tree_cost(gene, tree) for _, tree in network.all_switchings()})


def demo_network():
    # Two tree vertices sharing one reticulation, each with a private leaf.
    return Network({0: (1, 2), 1: (3, 5), 2: (4, 5), 5: (6,), 3: (), 4: (), 6: ()},
                   {3: "a", 4: "b", 6: "c"}).validate()


if __name__ == "__main__":
    n = demo_network()
    g = (("a", "c"), ("b", "c"))
    counts = Counter()
    front = exact_profile(g, n, counts)
    print("gene:", g)
    print("D/L Pareto frontier:", sorted(front))
    print("DP calls:", counts["dp_calls"])
    print("independent switching oracle:", sorted(enumeration_profile(g, n)))
