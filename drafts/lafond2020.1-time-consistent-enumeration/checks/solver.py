"""Exact enumeration of time-consistent species topologies.

All arithmetic is discrete. The completion oracle implements the good-split
criterion of Lafond--Hellmuth (2020), Definitions 5, 9 and Theorem 5, with
deliberate recomputation rather than the paper's incremental cubic optimization.
Species trees are nested tuples of taxon integers (no unary vertices).
"""
from dataclasses import dataclass
from itertools import combinations
from collections import defaultdict, deque


def taxa(t):
    return frozenset([t]) if isinstance(t, int) else frozenset().union(*(taxa(c) for c in t))


def tree(*children):
    assert len(children) >= 2
    return tuple(sorted(children, key=lambda c: min(taxa(c))))


def clusters(t):
    ans = {taxa(t)}
    if not isinstance(t, int):
        for c in t:
            ans |= clusters(c)
    return ans


def hierarchy(t):
    """Cluster representation and species arcs; nodes are frozensets."""
    cs, edges = clusters(t), []
    def walk(u):
        if not isinstance(u, int):
            for v in u:
                edges.append((taxa(u), taxa(v)))
                walk(v)
    walk(t)
    return cs, edges


def from_clusters(cs):
    cs = set(cs)
    full = max(cs, key=len)
    def rec(c):
        if len(c) == 1:
            return next(iter(c))
        kids = [d for d in cs if d < c and not any(d < e < c for e in cs)]
        return tree(*(rec(d) for d in kids))
    return rec(full)


def lca(cs, labels):
    labels = frozenset(labels)
    assert labels
    return min((c for c in cs if labels <= c), key=len)


def triple(a, b, c):
    assert len({a, b, c}) == 3
    return (min(a, b), max(a, b), c)


def displays(t, r):
    a, b, c = r
    cs = clusters(t)
    return lca(cs, (a, b)) < lca(cs, (a, b, c))


def displayed_triples(t):
    cs = clusters(t)
    ans = set()
    for a, b, c in combinations(sorted(taxa(t)), 3):
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            if lca(cs, (x, y)) < lca(cs, (x, y, z)):
                ans.add(triple(x, y, z))
    return ans


def restrict(t, keep):
    if isinstance(t, int):
        return t if t in keep else None
    out = [x for c in t if (x := restrict(c, keep)) is not None]
    if not out:
        return None
    return out[0] if len(out) == 1 else tree(*out)


def binary(t):
    return isinstance(t, int) or (len(t) == 2 and all(binary(c) for c in t))


def insertions(t, a):
    """One insertion above each old vertex, including the old root."""
    yield tree(t, a)
    if not isinstance(t, int):
        for i, c in enumerate(t):
            for child in insertions(c, a):
                yield tree(*(t[:i] + (child,) + t[i+1:]))


def all_binary(labels):
    labels = sorted(labels)
    if len(labels) == 1:
        yield labels[0]
    else:
        for t in all_binary(labels[:-1]):
            yield from insertions(t, labels[-1])


def defining_triples(t):
    """k-2 triples defining an arbitrary binary k-taxon tree.

    Every nonroot internal vertex contributes its two child representatives
    and a representative in its sibling. The induced Aho graphs have exactly
    the two child components at every recursive node.
    """
    assert binary(t)
    ans = []
    def walk(u):
        if isinstance(u, int):
            return
        for i, c in enumerate(u):
            if not isinstance(c, int):
                ans.append(triple(min(taxa(c[0])), min(taxa(c[1])), min(taxa(u[1-i]))))
                walk(c)
    walk(t)
    assert len(ans) == max(len(taxa(t)) - 2, 0)
    return ans


def components(vertices, edges):
    vertices = set(vertices)
    adj = {v: set() for v in vertices}
    for a, b in edges:
        if a in vertices and b in vertices:
            adj[a].add(b)
            adj[b].add(a)
    out = []
    while vertices:
        x = min(vertices)
        seen, stack = {x}, [x]
        while stack:
            u = stack.pop()
            for v in adj[u] - seen:
                seen.add(v)
                stack.append(v)
        vertices -= seen
        out.append(frozenset(seen))
    return out


def build(labels, triples):
    """Classical Aho BUILD compatibility test and a witness tree."""
    labels = frozenset(labels)
    if len(labels) == 1:
        return next(iter(labels))
    rs = [r for r in triples if set(r) <= labels]
    comps = components(labels, ((a, b) for a, b, _ in rs))
    if len(comps) < 2:
        return None
    kids = [build(c, rs) for c in comps]
    return None if any(c is None for c in kids) else tree(*kids)


def canonical_refinement(t):
    """Lexicographically least complete rooted-triple code extending t.

    Greedy compatibility queries compute the mathematical minimum; no
    enumeration of binary refinements is used.
    """
    labels = sorted(taxa(t))
    rs = displayed_triples(t)
    for a, b, c in combinations(labels, 3):
        opts = (triple(a, b, c), triple(a, c, b), triple(b, c, a))
        if any(r in rs for r in opts):
            continue
        for r in opts:
            if build(labels, rs | {r}) is not None:
                rs.add(r)
                break
        else:
            raise AssertionError('a tree must have a binary refinement')
    result = build(labels, rs)
    assert result is not None and binary(result)
    assert clusters(t) <= clusters(result)
    return result


@dataclass(frozen=True)
class Gene:
    kind: str
    children: tuple = ()  # tuples (Gene, is_transfer)
    species: int | None = None


def leaf(a):
    return Gene('L', (), a)


def event(kind, *kids):
    return Gene(kind, tuple((x, False) if isinstance(x, Gene) else x for x in kids))


def speciation(t):
    return leaf(t) if isinstance(t, int) else event('S', *(speciation(c) for c in t))


def records(g):
    nodes, edges, descendant = [], [], []
    pending = [(g, None, False)]
    while pending:
        node, parent, transfer = pending.pop()
        index = len(nodes)
        nodes.append(node)
        descendant.append({node.species} if node.kind == 'L' else set())
        if parent is not None:
            edges.append((parent, index, transfer))
        pending.extend((child, index, hgt) for child, hgt in reversed(node.children))
    for parent, child, transfer in reversed(edges):
        if not transfer:
            descendant[parent].update(descendant[child])
    return nodes, edges, {i: frozenset(labels) for i, labels in enumerate(descendant)}


def validate_gene(g):
    nodes, edges, ds = records(g)
    for i, nd in enumerate(nodes):
        if nd.kind == 'L':
            assert not nd.children and nd.species is not None
            continue
        assert len(nd.children) >= 2 and nd.kind in {'S', 'D', 'T'}
        out = [(j, tr) for u, j, tr in edges if u == i]
        assert nd.kind == 'T' or all(not tr for _, tr in out)
        if nd.kind == 'T':
            assert any(tr for _, tr in out) and any(not tr for _, tr in out)
        if nd.kind == 'S':
            assert all(not (ds[u] & ds[v]) for (u, _), (v, _) in combinations(out, 2))
        for j, tr in out:
            if tr:
                assert not (ds[i] & ds[j])
        assert ds[i]
    return frozenset(nd.species for nd in nodes if nd.kind == 'L')


def informative(g):
    nodes, edges, ds = records(g)
    out = set()
    for u, nd in enumerate(nodes):
        if nd.kind == 'S':
            kids = [v for x, v, _ in edges if x == u]
            for v in kids:
                for w in kids:
                    if v == w:
                        continue
                    for a, b in combinations(ds[v], 2):
                        for c in ds[w] - {a, b}:
                            out.add(triple(a, b, c))
    for u, v, tr in edges:
        if tr:
            for left, right in ((ds[u], ds[v]), (ds[v], ds[u])):
                for a, b in combinations(left, 2):
                    for c in right - {a, b}:
                        out.add(triple(a, b, c))
    return out


def auxiliary(g, s):
    nodes, edges, ds = records(g)
    cs, sedges = hierarchy(s)
    mu = {v: lca(cs, ds[v]) for v in range(len(nodes))}
    mapped = lambda v: ('s', mu[v]) if nodes[v].kind in {'S', 'L'} else ('g', v)
    es = {(('s', u), ('s', v)) for u, v in sedges}
    for u, v, tr in edges:
        es.add((mapped(u), mapped(v)))  # A1 includes transfer edges too.
        if tr:
            es.add((('s', lca(cs, mu[u] | mu[v])), ('g', u)))
    for u, nd in enumerate(nodes):
        if nd.kind in {'D', 'T'}:
            es.add((('g', u), ('s', mu[u])))
    vs = {('s', x) for x in cs} | {('g', v) for v in range(len(nodes))}
    return vs, es, mu


def peeled(vs, es):
    indeg, adj = {v: 0 for v in vs}, defaultdict(set)
    for u, v in es:
        adj[u].add(v)
        indeg[v] += 1
    q = deque(v for v in vs if not indeg[v])
    seen = set(q)
    while q:
        u = q.popleft()
        for v in adj[u]:
            indeg[v] -= 1
            if not indeg[v]:
                seen.add(v)
                q.append(v)
    return seen


def time_consistent(g, s):
    if not all(displays(s, r) for r in informative(g)):
        return False
    vs, es, _ = auxiliary(g, s)
    return peeled(vs, es) == vs


def attach(g, rs):
    """One binary duplication root per required triple; original T untouched."""
    for a, b, c in rs:
        gadget = event('S', event('S', leaf(a), leaf(b)), leaf(c))
        g = event('D', g, gadget)
    return g


def completion(g):
    """Good-split feasibility oracle; returns a binary species tree or None."""
    labels = sorted(validate_gene(g))
    if len(labels) == 1:
        return labels[0] if time_consistent(g, labels[0]) else None
    s = tree(*labels)
    nodes, edges, ds = records(g)
    rs = informative(g)
    while not binary(s):
        cs, sedges = hierarchy(s)
        vs, es, mu = auxiliary(g, s)
        q = peeled(vs, es)
        if any((('s', frozenset([a])), ('s', frozenset([a]))) in es for a in labels):
            return None
        changed = False
        for x in sorted(cs, key=lambda c: (len(c), tuple(sorted(c)))):
            children = [v for u, v in sedges if u == x]
            if len(children) <= 2 or not all(len(c) == 1 for c in children):
                continue
            if any(('s', p) not in q for p in cs if x < p):
                continue
            ge = {(a, b) for a, b, c in rs if {a, b, c} <= x}
            def clique(y):
                ge.update(combinations(sorted(y & x), 2))
            for u, v, _ in edges:
                if nodes[u].kind in {'D', 'T'} and ('g', u) not in q and nodes[v].kind == 'S':
                    clique(ds[v])
                if nodes[u].kind == nodes[v].kind == 'S' and mu[u] == x:
                    clique(ds[v])
            for u, nd in enumerate(nodes):
                if nd.kind in {'D', 'T'} and ('g', u) not in q:
                    clique(ds[u])
            comp = components(x, ge)
            if len(comp) > 1:
                a, b = comp[0], x - comp[0]
                added = [c for c in (a, b) if len(c) > 1]
                s = from_clusters(cs | set(added))
                changed = True
                break
        if not changed:
            return None
    return s if time_consistent(g, s) else None


def enumerate_binary(g, stats=None):
    labels = sorted(validate_gene(g))
    stats = stats if stats is not None else defaultdict(int)
    stats['oracle_calls'] += 1
    if completion(g) is None:
        return
    def rec(t, k):
        if k == len(labels):
            stats['binary_outputs'] += 1
            yield t
            return
        for child in insertions(t, labels[k]):
            stats['oracle_calls'] += 1
            if completion(attach(g, defining_triples(child))) is not None:
                yield from rec(child, k+1)
    yield from rec(labels[0], 1)


def owned_contractions(g, b, stats=None):
    """Hereditary deletion search, owned by its least binary refinement."""
    stats = stats if stats is not None else defaultdict(int)
    cs = clusters(b)
    full = taxa(b)
    removable = sorted((c for c in cs if 1 < len(c) < len(full)),
                       key=lambda c: (len(c), tuple(sorted(c))))
    def good(deleted):
        s = from_clusters(cs - deleted)
        stats['contraction_tests'] += 1
        return time_consistent(g, s) and canonical_refinement(s) == b
    def rec(i, deleted):
        if i == len(removable):
            stats['outputs'] += 1
            yield from_clusters(cs - deleted)
            return
        yield from rec(i+1, deleted)
        new = deleted | {removable[i]}
        if good(new):
            yield from rec(i+1, new)
    yield from rec(0, set())


def enumerate_all(g, stats=None):
    stats = stats if stats is not None else defaultdict(int)
    for b in enumerate_binary(g, stats):
        yield from owned_contractions(g, b, stats)


if __name__ == '__main__':
    g = event('D', event('S', leaf(0), leaf(1)), event('T', leaf(2), (leaf(3), True)))
    stats = defaultdict(int)
    for s in enumerate_all(g, stats):
        print(s)
    print(dict(stats))
