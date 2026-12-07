"""Construct and test the unweighted fixed-level reduction using actual DAG switchings."""
from collections import defaultdict
from itertools import combinations, permutations, product
from math import isqrt
from random import Random

rng = Random(4111)


def generator(k):
    r = ("root",)
    if k == 1:
        return [(r, ("sink", 1))]*2, [("sink", 1)], 1
    edges = [(r, (lane, 1)) for lane in ("L", "R")]
    for j in range(1, k):
        for lane in ("L", "R"):
            edges.append(((lane, j), ("sink", j)))
            edges.append(((lane, j), (lane, j+1) if j+1 < k else ("sink", k)))
    target = edges.index((("L", k-1), ("sink", k)))
    return edges, [("sink", j) for j in range(1, k+1)], target


def trip(a, b, c):
    return min(a, b), max(a, b), c


class Switchings:
    def __init__(self, edges, leaves):
        parents = defaultdict(list)
        for u, v in edges:
            parents[v].append(u)
        nodes = {t for edge in edges for t in edge}
        ids = {u: i for i, u in enumerate(nodes)}
        hybrid = [v for v in nodes if len(parents[v]) == 2]
        self.masks = []
        for bits in product((0, 1), repeat=len(hybrid)):
            pick = dict(zip(hybrid, bits))
            memo = {}
            def anc(v):
                if v not in memo:
                    memo[v] = (1 << ids[v]) | (anc(parents[v][pick.get(v, 0)]) if parents[v] else 0)
                return memo[v]
            self.masks.append({lab: anc(u) for lab, u in leaves.items()})

    def has(self, t):
        a, b, c = t
        return any(M[a] & M[b] & ~M[c] for M in self.masks)


def network(k, regions):
    """An edge side has an ordered list of exits, each exit carrying a group of labels."""
    arcs, sinks, _ = generator(k)
    edges, leaves = [], {}
    def attach(u, group):
        assert group
        for a in group[:-1]:
            node = ("branch", len(edges))
            v = ("taxon", a)
            edges.extend([(u, node), (node, v)])
            leaves[a] = v
            u = node
        a = group[-1]
        v = ("taxon", a)
        edges.append((u, v))
        leaves[a] = v
    for i, (u, v) in enumerate(arcs):
        for j, group in enumerate(regions.get(i, [])):
            port = ("port", i, j)
            edges.append((u, port))
            attach(port, group)
            u = port
        edges.append((u, v))
    for j, u in enumerate(sinks, len(arcs)):
        groups = regions[j]
        attach(u, [a for group in groups for a in group])
    return Switchings(edges, leaves)


def frame(k):
    arcs, sinks, target = generator(k)
    nside = len(arcs)+len(sinks)
    marks = [(s, 0) for s in range(nside)]
    if k == 1:
        marks.insert(1, (0, 1))
    z = marks.index((target, 0))
    x = len(marks)-1
    regs = defaultdict(list)
    for a, (s, _) in enumerate(marks):
        regs[s].append([a])
    N = network(k, regs)
    Q = {trip(a, b, c) for a, b, c in permutations(range(len(marks)), 3) if a < b and N.has((a,b,c))}
    return marks, x, z, Q


def links(m):
    l = isqrt(m-1)+1
    graph = []
    for a, b in product(range(l), repeat=2):
        u = a*l+b
        for i, j in ((a+2*b,b), (a+2*b+1,b), (a,b+2*a), (a,b+2*a+1)):
            v = (i%l)*l+j%l
            if u != v:
                graph.append((u, v))
    return l*l, graph


def construct(k, arcs, use_links):
    marks, x, z, Q = frame(k)
    private = defaultdict(list)
    guards, data = set(), set()
    size, edges = links(len(arcs)) if use_links else (1, [])
    next_tag = max(max(e) for e in arcs)+1
    anchors = [(next_tag+2*i, next_tag+2*i+1) for i in range(size)]
    next_tag += 2*size
    counts = defaultdict(set)
    def add(placements, kind):
        nonlocal next_tag
        p = {}
        for j in range(len(marks)):
            if j in (x, z):
                continue
            p[j] = next_tag
            private[j].append(next_tag)
            next_tag += 1
        group = set()
        for xx, zz in placements:
            rename = dict(p)
            rename[x], rename[z] = xx, zz
            group.update(trip(rename[a], rename[b], rename[c]) for a, b, c in Q)
        assert guards.isdisjoint(group)
        guards.update(group)
        counts[kind].add(len(group))
    for i, (u,v) in enumerate(arcs):
        xx, zz = anchors[i if use_links else 0]
        add([(xx,zz),(xx,u),(xx,v)], "local")
        data.add(trip(xx,v,u))
    for i,j in edges:
        a,b = anchors[i]
        c,d = anchors[j]
        for _ in range(5):
            add([(a,b),(a,d),(c,d)], "link")
    assert len(data) == len(arcs) and guards.isdisjoint(data)
    for values in counts.values():
        assert len(values) == 1
    def witness(order):
        regs = defaultdict(list)
        for a, (s, _) in enumerate(marks):
            if a == z:
                regs[s].extend([[v] for _,v in anchors]+[[v] for v in order])
            elif a == x:
                regs[s].append([a for a,_ in anchors])
            else:
                regs[s].append(private[a])
        return network(k, regs)
    return guards, data, counts, witness


def local_tests():
    alternatives = 0
    for k in range(1, 5):
        marks, x, z, Q = frame(k)
        n = len(marks)
        for a in [x,z]:
            expected = marks[a][0]
            for side in range(max(s for s,_ in marks)+1):
                base = defaultdict(list)
                for j,(s,_) in enumerate(marks):
                    base[s].append([j])
                for pos in range(len(base[side])+1):
                    regs = {s:[t[:] for t in v] for s,v in base.items()}
                    regs[side].insert(pos,[n])
                    N = network(k, regs)
                    renamed = (trip(*(n if t==a else t for t in r)) for r in Q)
                    valid = all(N.has(t) for t in renamed)
                    assert valid == (expected == side), (k,a,side,pos)
                    alternatives += 1
        # Within one exit a and b must stay together against x.
        base = defaultdict(list)
        for j,(s,_) in enumerate(marks):
            base[s].append([j])
        base[marks[z][0]].insert(0,[n,n+1])
        N = network(k, base)
        assert N.has((n,n+1,x)) and not N.has((n,x,n+1)) and not N.has((n+1,x,n))
    return alternatives


def run_canonical():
    arcs = [(0,1),(1,2),(2,0)]
    checked = 0
    for k in range(1, 5):
        small = construct(k,arcs,False)
        large = construct(k,arcs,True)
        for guards,data,counts,make in (small,large):
            for order in permutations(range(3)):
                N = make(order)
                assert all(N.has(t) for t in guards)
                assert sum(N.has(t) for t in data) == sum(order.index(u)<order.index(v) for u,v in arcs)
                checked += len(guards)+len(data)
        print("level", k, "guards per local/link group", small[2]["local"], large[2]["link"])
    return checked


def expander_tests():
    checked = 0
    for m in (1,2,5,10):
        n, edges = links(m)
        if n <= 9:
            for mask in range(1, 1<<n):
                U = {u for u in range(n) if mask & (1<<u)}
                if 2*len(U) <= n:
                    boundary = sum((u in U) != (v in U) for u,v in edges)
                    diff = 8*len(U)-2*boundary
                    assert diff <= 0 or diff*diff <= 50*len(U)**2
        for trial in range(250):
            kept, g = set(), defaultdict(set)
            for i,(u,v) in enumerate(edges):
                if rng.random() > (trial%10)/10:
                    kept.add(i)
                    g[u].add(v)
                    g[v].add(u)
            rest = set(range(n))
            largest = 0
            while rest:
                queue = [rest.pop()]
                count = 0
                while queue:
                    w = queue.pop()
                    count += 1
                    for v in g[w] & rest:
                        queue.append(v)
                        rest.remove(v)
                largest = max(largest, count)
            assert n-largest <= 5*(len(edges)-len(kept))
            checked += 1
    return checked


def cover_tests():
    checked = 0
    for mask in range(1,8):
        und = [e for j,e in enumerate(combinations(range(3),2)) if mask & (1<<j)]
        vertices = {v for e in und for v in e}
        dig = [(2*v,2*v+1) for v in vertices] + [(2*u+1,2*v) for e in und for u,v in (e,e[::-1])]
        minimum = min(len(S) for a in range(4) for S in combinations(range(3),a)
                      if all(u in S or v in S for u,v in und))
        best = 0
        for perm in permutations(sorted({v for e in dig for v in e})):
            backward = [(u,v) for u,v in dig if perm.index(u)>perm.index(v)]
            cover = {u//2 for u,_ in backward}
            assert all(u in cover or v in cover for u,v in und)
            best = max(best,len(dig)-len(backward))
            checked += 1
        assert best == len(dig)-minimum
    return checked


if __name__ == "__main__":
    print("alternative labelled frame placements", local_tests())
    print("canonical DAG triplet evaluations", run_canonical())
    print("damaged expander component bounds", expander_tests())
    print("cover decodings", cover_tests())
