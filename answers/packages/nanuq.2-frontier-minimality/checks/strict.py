"""Check the strict split graphs by paths, cuts, cyclic orders and face walks."""

from collections import Counter, deque
from itertools import combinations
import contextlib
import io

with contextlib.redirect_stdout(io.StringIO()):
    import verify_five as base
    import verify as hexagon


def graph_check(xy, links, codes, leaves, expect_faces, outer, splits):
    g = {v: {} for v in xy}
    for a, b, c in links:
        assert a != b and a in xy and b in xy and b not in g[a]
        assert codes[a] ^ codes[b] == {c}
        g[a][b] = g[b][a] = c
    assert len(xy) == len(set(xy.values())) == len(set(map(frozenset, codes.values())))
    for x, y, _ in links:
        for z in g.keys() - {x, y}:
            assert not base.onseg(xy[x], xy[y], xy[z])
    for (a, b, _), (c, d, _) in combinations(links, 2):
        if len({a, b, c, d}) == 4:
            assert not base.intersect(xy[a], xy[b], xy[c], xy[d])
    for x in g:
        ds = {x: 0}
        todo = deque([x])
        while todo:
            v = todo.popleft()
            for u in g[v]:
                if u not in ds:
                    ds[u] = ds[v] + 1
                    todo.append(u)
        for y in g:
            assert ds[y] == len(codes[x] ^ codes[y]), (x, y)
    for c, taxonset in splits.items():
        parts = base.comps(g, links, c)
        assert len(parts) == 2
        assert taxonset in [{t for t, v in leaves.items() if v in part} for part in parts]

    # The determinant tests exclude coincident rays. Sort by the half plane and cross product.
    from functools import cmp_to_key
    order = {}
    for x, (a, b) in xy.items():
        def half(y):
            c,d = xy[y]
            return int(d < b or (d == b and c < a))

        def compare(y, z):
            return half(y) - half(z) or -base.cross(xy[x], xy[y], xy[z])

        order[x] = sorted(g[x], key=cmp_to_key(compare))
    todo = {(x, y) for x in g for y in g[x]}
    faces = []
    while todo:
        first = a,b = next(iter(todo))
        face = []
        while True:
            todo.remove((a, b))
            face.append(a)
            a,b = b,order[b][order[b].index(a)-1]
            if (a,b) == first:
                break
        faces.append(face)
    assert len(faces) == len(links) - len(xy) + 2
    outside = []
    inside = []
    for f in faces:
        pairs = list(zip(f, f[1:] + f[:1]))
        twice_area = sum(base.cross((0,0),xy[x],xy[y]) for x,y in pairs)
        if twice_area < 0:
            assert set(leaves.values()) <= set(f)
            outside.append({frozenset(e) for e in pairs})
        else:
            assert twice_area > 0
            if len(f) == 4:
                a,b,c,d = f
                assert g[a][b] == g[c][d] and g[b][c] == g[d][a]
                assert all(xy[a][i]+xy[c][i] == xy[b][i]+xy[d][i] for i in range(2))
            inside.append(frozenset(f))
    assert len(outside) == 1 and len(outside[0]) == outer
    assert Counter(inside) == Counter(map(frozenset,expect_faces)), (inside,expect_faces)


def draw_dart(p):
    coords = dict(base.COORD)
    codes = {x: {c for i,c in enumerate(('A1','A2','B2','B3')) if base.BITS[x] & (8 >> i)}
             for x in range(8)}
    for t, v in zip('abcde', base.LEAF_ATTACH):
        codes['t'+t] = codes[v] | {'T'+t}
    edges = base.graph(True)
    faces = list(base.FACES)
    for i,(a,b,c) in enumerate(((0,1,2),(3,4,5),(6,7,0))):
        if not (p >> i) & 1:
            continue
        v = 13+i
        coords[v] = tuple(coords[a][j]+coords[c][j]-coords[b][j] for j in range(2))
        codes[v] = codes[a] ^ codes[b] ^ codes[c]
        edges.extend([(a,v,next(iter(codes[b]^codes[c]))),(v,c,next(iter(codes[a]^codes[b])))])
        faces.append((a,v,c,b))
    graph_check(coords,edges,codes,{t:'t'+t for t in 'abcde'},faces,13,base.SPLITS)
    assert len(edges) == 15 + 2*p.bit_count()
    return frozenset(map(frozenset, codes.values()))


def six(center):
    core = list(hexagon.CORE)
    coords = {x:hexagon.xyz(x) for x in core}
    leaves = {t:t for t in 'abcdef'}
    coords.update(dict(zip('abcdef', [(-2,-4),(4,-4),(7,2),(4,8),(-2,8),(-5,2)])))
    if center is not None:
        coords[center] = hexagon.xyz(center)
    codes = {x:{c for i,c in enumerate('ABC') if x & (1<<i)} for x in coords if isinstance(x,int)}
    for x,t in zip(core,'abcdef'):
        codes[t] = codes[x] | {'t'+t}
    edges = [(x,y,next(iter(codes[x]^codes[y]))) for x,y in combinations(coords,2)
             if len(codes[x]^codes[y]) == 1]
    if center is None:
        cells = [core]
    else:
        cells = [[core[i],core[(i+1)%6],core[(i+2)%6],center] for i in range(int(center==5),6,2)]
    graph_check(coords,edges,codes,leaves,cells,12,hexagon.EXPECTED)
    print('Hexagon center', center, 'frontier 12, total', len(edges))


if __name__ == '__main__':
    assert len({draw_dart(p) for p in range(8)}) == 8
    print('Level-one cycle, frontier 13, totals 15, 17, 19, 21')
    for filling in (None, 2, 5):
        six(filling)
