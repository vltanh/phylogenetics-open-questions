"""Finite checks on actual labelled networks and the graph reductions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path
from random import Random
import sys


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "algorithms"))
from transfer import (Instance, Network, decode, encode, fallback_order, frame, links,
                      network, private, subcubic, trip)


rng = Random(4111)


def blobs(N, k):
    """Find maximal nontrivial blocks by an undirected depth first search."""
    seen, low, stack, blocks = {}, {}, [], []

    def search(u, prev):
        low[u] = seen[u] = len(seen)
        for v in N.children[u] + N.parents[u]:
            if v == prev:
                continue
            if v in seen:
                if seen[v] < seen[u]:
                    low[u] = min(low[u], seen[v])
                    stack.append((u, v))
            else:
                stack.append((u, v))
                search(v, u)
                low[u] = min(low[u], low[v])
                if low[v] >= seen[u]:
                    B = set()
                    while True:
                        e = stack.pop()
                        B.update(e)
                        if e == (u, v):
                            break
                    if len(B) >= 3:
                        blocks.append(B)
    search(N.root, None)
    assert not stack and len(seen) == len(N.nodes)
    for B in blocks:
        retics = sum(len(N.parents[t]) == 2 for t in B)
        assert retics <= k
        assert sum(a in B and b in B for a, b in N.edges) == len(B) - 1 + retics
        assert sum(a in B and b not in B for a, b in N.edges) >= 3
    return blocks


def partitions(leaves):
    if not leaves:
        yield []
        return
    x, *rest = leaves
    for groups in partitions(rest):
        yield [(x,)] + groups
        for i, group in enumerate(groups):
            yield groups[:i] + [(x,) + group] + groups[i+1:]


def shapes(labels):
    """Root split or a gall with nonempty pieces on its exits."""
    if len(labels) == 1:
        yield ("tip", labels[0])
        return
    for groups in partitions(labels):
        if len(groups) < 2:
            continue
        for pieces in product(*(list(shapes(U)) for U in groups)):
            if len(groups) == 2:
                yield ("split",) + pieces
            else:
                for s in permutations(pieces):
                    for cut in range(len(s)):
                        left, right = s[1:1+cut], s[1+cut:]
                        if left < right:
                            yield ("gall", s[0], left, right)


def realize(shape):
    edges, leaves = [], {}

    def descend(u, item):
        tag = item[0]
        if tag == "tip":
            leaves[item[1]] = u
        elif tag == "split":
            for subtree in item[1:]:
                v = ("branch", len(edges))
                edges.append((u, v))
                descend(v, subtree)
        else:
            sink = ("sink", len(edges))
            for side in item[2:]:
                v = u
                for subtree in side:
                    w, tip = ("port", len(edges)), ("tip", len(edges))
                    edges.extend([(v, w), (w, tip)])
                    descend(tip, subtree)
                    v = w
                edges.append((v, sink))
            v = ("branch", len(edges))
            edges.append((sink, v))
            descend(v, item[1])
    descend("root", shape)
    return Network(edges, leaves)


def rigidity():
    Q = frame(1)[3]
    fits = []
    for shape in shapes(tuple(range(4))):
        N = realize(shape)
        blobs(N, 1)
        if all(map(N.oracle(), Q)):
            fits.append(shape)
    assert fits == [("gall", ("tip", 3), (("tip", 0), ("tip", 1)), (("tip", 2),))]
    Q = frame(2)[3]
    symmetric = {p for p in permutations(range(8))
                 if all(trip(p[a], p[b], p[c]) in Q for a, b, c in Q)}
    flip = (1, 0, 4, 5, 2, 3, 6, 7)
    swap = (0, 1, 3, 2, 5, 4, 7, 6)
    assert symmetric == {tuple(range(8)), flip, swap, tuple(flip[i] for i in swap)}
    for k in range(1, 5):
        slots, x, z, Q = frame(k)
        n = len(slots)
        base = defaultdict(list)
        for i, side in enumerate(slots):
            base[side].append([i])
        for a in [x, z]:
            for side in range(max(slots) + 1):
                for pos in range(len(base[side]) + 1):
                    regions = {s: groups.copy() for s, groups in base.items()}
                    regions[side].insert(pos, [n])
                    N = network(k, regions)
                    has = N.oracle()
                    assert len(blobs(N, k)) == 1
                    good = all(has(trip(*(n if u == a else u for u in t))) for t in Q)
                    assert good == (side == slots[a]), (k, a, side, pos)
        base[slots[z]].insert(0, [n, n+1])
        has = network(k, base).oracle()
        assert has((n, n+1, x)) and not has((n, x, n+1)) and not has((n+1, x, n))
    print("PASS exhaustive reduced level-one frames, level-two label symmetries and marker moves")


def recovered(T, N, one=False):
    assert set(N.leaves) == set(range(len(T.labels)))
    blocks = blobs(N, T.k)
    if one:
        assert len(blocks) == 1
    has = N.oracle()
    value = sum(map(has, T.dense))
    r = T.recover(N)
    assert len(set(r)) == len(r)
    assert value <= len(T.guards) + T.forward(r)
    for i, packet in enumerate(T.local):
        tests = [trip(T.labels[a], T.labels[b], T.labels[c]) for a, b, c in packet | {T.data[i]}]
        if all(map(has, tests)):
            u, v = T.arcs[i]
            assert r[u] < r[v]
    return value


def canonical():
    arcs = [(0, 1), (1, 2), (2, 0)]
    known = {1: (7, 12, 17, 18, 18), 2: (98, 131, 164, 179, 102),
             3: (477, 574, 671, 727, 307), 4: (1330, 1524, 1718, 1841, 635)}
    for k, expected in known.items():
        slots, x, z, Q = frame(k)
        direct, shared, linked = [Instance(k, arcs, mode) for mode in ("direct", "shared", "linked")]
        B, H, C = len(direct.local[0]), len(shared.local[0]), len(linked.extra[0])
        occ = Counter(a for t in Q for a in t)
        assert set(occ) == set(range(len(slots)))
        cap = max(3*(occ[z]+1), min(B+1, 2*max(occ.values())+1))
        assert (len(Q), B, H, C, cap) == expected
        row = (k, len(slots), len(Q), B, occ[z], max(occ.values()), cap, B+1)
        manuscript = Path(__file__).resolve().parents[1] / "docs/paper.tex"
        assert " & ".join(map(str, row)) + r"\\" in manuscript.read_text().splitlines()
        gap = Fraction(2, 252 + 375*B)
        assert 2*(1-gap)/(2 + 3*gap*B) == Fraction(125, 126)
        if k == 1:
            assert 1-gap == Fraction(2375, 2376)
        assert B == len(Q) + occ[z] and H == len(Q) + 2*occ[z]
        print(f"PASS level {k}, profile {len(Q)}, direct {B}, anchored {H}, link {C}, degree cap {cap}")
        for T in (direct, shared, linked):
            assert len(T.observations) == len(T.dense) == sum(map(len, T.local + T.extra)) + len(arcs)
            counts = Counter(a for t in T.dense for a in t)
            assert set(counts) == set(range(len(T.labels)))
            if T is direct:
                assert max(counts.values()) <= cap
                assert all(counts[T.labels[3*v]] == 2*(occ[z]+1) for v in range(3))
            if T is linked:
                assert max(counts.values()) <= max(2*(H+1), H+1+40*C)
            for order in permutations(range(3)):
                N = T.synthesize(order)
                value = recovered(T, N, one=True)
                assert value == len(T.guards) + T.forward(order)
    anti = Instance(2, [(0, 2), (2, 0)])
    assert recovered(anti, anti.synthesize([0, 1, 2])) == len(anti.guards) + 1


def nested():
    """A chain of comparisons whose consecutive guarded frames occupy different blobs."""
    for k, m in [(1, 4), (2, 3), (3, 2)]:
        arcs = [(i, i+1) for i in range(m)]
        T = Instance(k, arcs)
        slots, x, z, Q = frame(k)
        edges, leaves = [], {}
        for i, (u, v) in enumerate(arcs):
            regions = defaultdict(list)
            for a, side in enumerate(slots):
                labels = [3*u, 3*v] if a == z else [6*i+1 if a == x else private(i, a)]
                regions[side].extend([[T.labels[t]] for t in labels])
            N = network(k, regions)
            root = leaves.pop(T.labels[3*u]) if i else "root"

            def embed(p):
                return root if p == N.root else (i, p)
            edges.extend((embed(a), embed(b)) for a, b in N.edges)
            leaves.update((a, embed(p)) for a, p in N.leaves.items())
        combined = Network(edges, leaves)
        assert len(blobs(combined, k)) == m
        assert recovered(T, combined) == len(T.observations)
        for _ in range(40):
            trial = leaves.copy()
            for _ in range(rng.randrange(1, 6)):
                u, v = rng.sample(list(trial), 2)
                trial[u], trial[v] = trial[v], trial[u]
            recovered(T, Network(edges, trial))
    print("PASS rank recovery on nested frames, shared vertices and relabelled competitors")


def expander_tests():
    for m in range(1, 300):
        assert len(links(m)) <= 16*m
        assert max(Counter(u for e in links(m) for u in e).values(), default=0) <= 8
    for m in (1, 2, 5, 10, 17, 101):
        edges = links(m)
        n = (1 + int((m - 1)**0.5))**2
        if n <= 9:
            for mask in range(1, 1 << n):
                U = {u for u in range(n) if mask & (1 << u)}
                if 2*len(U) <= n:
                    boundary = sum((u in U) != (v in U) for u, v in edges)
                    diff = 8*len(U) - 2*boundary
                    assert diff <= 0 or diff*diff <= 50*len(U)**2
        for trial in range(250):
            kept, graph = set(), defaultdict(set)
            for i, (u, v) in enumerate(edges):
                if rng.random() > (trial % 10)/10:
                    kept.add(i)
                    graph[u].add(v)
                    graph[v].add(u)
            rest = set(range(n))
            largest = 0
            while rest:
                queue = [rest.pop()]
                count = 0
                while queue:
                    w = queue.pop()
                    count += 1
                    for v in graph[w] & rest:
                        queue.append(v)
                        rest.remove(v)
                largest = max(largest, count)
            assert n - largest <= 5*(len(edges) - len(kept))
    print("PASS shear incidences, small cuts and damaged multigraph components")


def orders():
    pairs = list(combinations(range(4), 2))
    for selections in product((-1, 0, 1), repeat=len(pairs)):
        arcs = [e[::d] for d, e in zip(selections, pairs) if d]
        ranks = fallback_order(4, arcs)
        assert sorted(ranks) == list(range(4))
        assert 3*sum(ranks[u] < ranks[v] for u, v in arcs) >= 2*len(arcs)
    print("PASS subcubic orientation fallback and degree-three ratio arithmetic")


def cover_tests():
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for choices in product((False, True), repeat=len(possible)):
            E = [e for use, e in zip(choices, possible) if use]
            if {v for e in E for v in e} != set(range(n)):
                continue
            D = subcubic(n, E)
            assert max(Counter(u for e in D for u in e).values()) <= 3
            assert len(set(D)) == len(D) == 5*n + 2*len(E)
            assert not any((v, u) in D for u, v in D)
            r = fallback_order(6*n, D)
            assert 3*sum(r[i] < r[j] for i, j in D) >= 2*len(D)
            covers = [{v for v in range(n) if mask & (1 << v)} for mask in range(1 << n)]
            covers = [C for C in covers if all(u in C or v in C for u, v in E)]
            best = min(map(len, covers))
            assert len(D) <= 26*best
            for C in covers:
                ranks = encode(n, C)
                assert len(set(ranks)) == 6*n
                assert decode(D, ranks) == C
                assert sum(ranks[u] >= ranks[v] for u, v in D) == len(C)
            for _ in range(120):
                order = rng.sample(range(6*n), 6*n)
                C = decode(D, order)
                assert C in covers
                assert len(C) <= sum(order[u] >= order[v] for u, v in D)
    D = subcubic(4, [(0, 1), (0, 2), (0, 3)])
    T = Instance(1, D)
    N = T.synthesize(encode(4, {0}))
    assert recovered(T, N, one=True) == len(T.dense) - 1
    assert decode(D, T.recover(N)) == {0}
    assert max(Counter(u for e in T.dense for u in e).values()) <= 18
    print("PASS subcubic cover transfer, tight star bound and one-blob synthesis")


if __name__ == "__main__":
    rigidity()
    canonical()
    nested()
    expander_tests()
    orders()
    cover_tests()
