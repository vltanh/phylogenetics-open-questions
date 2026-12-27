from collections import defaultdict
from itertools import combinations, product
from math import prod
from random import Random
from linear_contacts import contacts as direct_contacts, mst_summary


def distances(edges, taxa):
    adj = defaultdict(list)
    for u, v, w in edges:
        adj[u].append((v, w)); adj[v].append((u, w))
    out = []
    for x in taxa:
        ds, stack = {}, [(x, None, 0)]
        while stack:
            v, prev, dist = stack.pop()
            ds[v] = dist
            stack.extend((z, v, dist+w) for z, w in adj[v] if z != prev)
        out.append([ds[y] for y in taxa])
    return out


def contacts(d):
    n = len(d)
    points = {}
    for i, j in combinations(range(n), 2):
        lam = d[i][j]
        profile = tuple(2*max(d[i][z], d[j][z])-lam for z in range(n))
        if min(profile) != lam:
            continue
        if profile in points:
            continue
        near = [z for z in range(n) if profile[z] == lam]
        groups = []
        for z in near:
            for g in groups:
                if d[z][g[0]] < lam:
                    assert all(d[z][t] < lam for t in g)
                    g.append(z); break
            else:
                groups.append([z])
        assert len(groups) >= 2
        points[profile] = lam, groups
    return list(points.values())


def prufer_tree(n, code):
    deg = [1]*n
    for v in code: deg[v] += 1
    edges = set()
    for v in code:
        u = next(i for i in range(n) if deg[i] == 1)
        edges.add(tuple(sorted((u,v))))
        deg[u] -= 1; deg[v] -= 1
    edges.add(tuple(i for i in range(n) if deg[i] == 1))
    return edges


def check(d):
    n = len(d)
    pts = contacts(d)
    assert sum(len(gs)-1 for _, gs in pts) == n-1
    predicted_count = prod(prod(map(len, gs))*sum(map(len, gs))**(len(gs)-2) for _,gs in pts)
    predicted_weight = sum(lam*(len(gs)-1) for lam,gs in pts)
    allowed = {}
    for p, (lam, gs) in enumerate(pts):
        for a,b in combinations(range(len(gs)),2):
            for u,v in product(gs[a], gs[b]):
                e = tuple(sorted((u,v)))
                assert e not in allowed and d[u][v] == lam
                allowed[e] = p, a, b
    best = None; winners = []
    for code in product(range(n), repeat=n-2):
        edges = prufer_tree(n, code)
        cost = sum(d[u][v] for u,v in edges)
        if best is None or cost < best:
            best, winners = cost, [edges]
        elif cost == best:
            winners.append(edges)
    assert best == predicted_weight
    assert len(winners) == predicted_count
    assert set().union(*winners) == set(allowed)
    for edges in winners:
        chosen = defaultdict(list)
        for e in edges:
            p,a,b = allowed[e]; chosen[p].append((a,b))
        for p,(_,gs) in enumerate(pts):
            assert len(chosen[p]) == len(gs)-1
            seen = {0}
            for _ in gs:
                for a,b in chosen[p]:
                    if a in seen or b in seen: seen.update((a,b))
            assert len(seen) == len(gs)
    return len(winners)


def check_tree(edges, taxa):
    taxa = list(taxa)
    d = distances(edges, taxa)
    expected_count = check(d)
    pts = contacts(d)
    direct = direct_contacts(edges, taxa)
    assert sorted((w, sorted(map(len, gs))) for w, gs in pts) == sorted(
        (w, sorted(a for a, _ in gs)) for w, gs in direct)
    weight, count, witness = mst_summary(edges, taxa)
    assert count == expected_count
    assert weight == sum(w*(len(gs)-1) for w, gs in pts)
    assert len(witness) == len(taxa)-1
    ix = {x: i for i, x in enumerate(taxa)}
    assert sum(d[ix[x]][ix[y]] for x,y in witness) == weight
    seen = {taxa[0]}
    for _ in taxa:
        for x,y in witness:
            if x in seen or y in seen: seen.update((x,y))
    assert seen == set(taxa)
    return count


def main():
    assert mst_summary([], [0]) == (0, 1, [])
    assert mst_summary([(0, 1, 2), (1, 2, 7)], [0, 1]) == (2, 1, [(0, 1)]) or mst_summary([(0, 1, 2), (1, 2, 7)], [0, 1]) == (2, 1, [(1, 0)])
    rng = Random(29)
    checked = 0
    for n in range(2,7):
        # Equal star: every labelled spanning tree is an MST.
        assert check_tree([(i,n,1) for i in range(n)],range(n)) == n**(n-2)
        checked += 1
        for _ in range(20):
            # Random tree with internal taxa allowed.
            edges = [(i,rng.randrange(i),rng.randint(1,4)) for i in range(1,n)]
            check_tree(edges,range(n)); checked += 1
            # Random binary leaf tree by edge subdivision.
            e = [(0,1,rng.randint(1,4))]
            for i in range(2,n):
                j = rng.randrange(len(e)); u,v,_ = e.pop(j); t = n+i
                e += [(u,t,rng.randint(1,4)),(v,t,rng.randint(1,4)),(i,t,rng.randint(1,4))]
            check_tree(e,range(n)); checked += 1
    print(f'{checked} weighted trees: exact Prüfer enumeration agrees with both contact algorithms, counts, weights and MST witnesses.')


if __name__ == '__main__':
    main()
