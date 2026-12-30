"""Enumerate matrix conflicts, paired adjacency lists and hidden list probes."""
from itertools import combinations, permutations, product
from random import Random

from verify import biconvex, connected, cover_graph, recognition_graph
from verify_intervals import check


def check_sites(factory, p, q, offset):
    m, n, base = factory(p, q)
    original = [{x} for x in range(m+n)] + [{x, m+y} for x, y in sorted(base)]
    for i, j in product(range(p), range(q)):
        rows = list(original)
        rows[i+offset] = {i+offset, m+j+2-offset}
        expected = factory(p, q, (i, j))[2]
        actual = set()
        for x, y in combinations(range(m+n), 2):
            pairs = {(x in row, y in row) for row in rows}
            assert (0, 1) in pairs or (1, 0) in pairs
            if {(1, 1), (0, 1), (1, 0)} <= pairs:
                assert x < m <= y
                actual.add((x, y-m))
        assert expected == actual


def check_twins(p, q):
    m, n = 2*p+1, 2*q
    seen_slots = set()
    for tag in [None, *product(range(p), range(q))]:
        rows = [[2*j+(s ^ ((i, j) == tag)) for j in range(q)]
                for i, s in product(range(p), range(2))]
        rows.append(list(range(n)))
        edges = {(x, y) for x in range(m) for y in rows[x]}
        cols = [[x for x in range(m) if (x, y) in edges] for y in range(n)]
        assert connected(m, n, edges)
        assert all(len(c) == p+1 for c in cols)
        assert all(r == sorted(r) for r in rows)
        if tag is None:
            base = rows + cols
            assert biconvex(m, n, edges)
        else:
            i, j = tag
            changed = {(a, b) for a, row in enumerate(rows+cols)
                       for b, v in enumerate(row) if base[a][b] != v}
            assert len(changed) == 4 and not changed & seen_slots
            seen_slots |= changed
            x = [2*u+s for u, s in product((i, (i+1) % p), range(2))]
            y = [2*v+s for v, s in product((j, (j+1) % q), range(2))]
            induced = {(a, b) for a, u in enumerate(x) for b, v in enumerate(y) if (u, v) in edges}
            assert len(induced) == 8 and connected(4, 4, induced) and not biconvex(4, 4, induced)


def stairs(k):
    top = [[0, 8*k-1]]*(8*k)
    middle = [[x-(x % 4)//2, x+8*k] for x in range(8*k)]
    bottom = [[8*k+x+1+x % 2, x+16*k] for x in range(8*k)]
    return top + middle + bottom


def lists(k, rows):
    n = 24*k
    left = [set(range(a, b+1)) for a, b in rows]
    right = [set() for _ in range(n)]
    for x, neighbors in enumerate(left):
        for y in neighbors:
            right[y].add(x)
    assert connected(n, n, {(x, y) for x in range(n) for y in left[x]})
    return left, right


def check_stair(k):
    rng = Random(k)
    n = 24*k
    old = stairs(k)
    origin = lists(k, old)
    size = check(n, old)
    assert size["biconvex"] and size["cover"]["size"] == n
    touched = set()
    for i in range(k):
        a, c = 8*k+4*i, 16*k+4*i
        pos = [[a, c, c+1, a+2], [4*i, a+1, c+1, a+2]]
        new = list(old)
        for x, delta in zip(pos[0], (1, 1, -1, -1), strict=True):
            new[x] = [t+delta for t in old[x]]
        size = check(n, new)
        assert size["biconvex"] and size["cover"]["size"] == n-1
        change = lists(k, new)
        order = list(range(k+1))
        rng.shuffle(order)
        for side in (0, 1):
            assert {v for v in range(n) if origin[side][v] != change[side][v]} == set(pos[side])
            for h, v in enumerate(pos[side]):
                assert (side, v) not in touched
                touched.add((side, v))
                u = pos[1-side][h]
                w = pos[1-side][(h+1-2*side) % 4]
                block = ([4, 12, 12, 4], [4, 12, 20, 12])[side][h]
                fillers = list(range(block*k, block*k+k))
                x = origin[side][v]
                y = change[side][v]
                assert x-y == {u} and y-x == {w}
                tails = [sorted(S-{a}-set(fillers)) for S, a in ((x, u), (y, w))]
                assert tails[0] == tails[1]
                left = [[u, *fillers][z] for z in order] + tails[0]
                right = [[w, *fillers][z] for z in order] + tails[1]
                assert set(left) == x and set(right) == y
                assert len(left) == len(x) == len(y) == len(right)
                assert [j for j in range(len(x)) if left[j] != right[j]] == [order.index(0)]


def check_layouts():
    for k in (1, 2, 3):
        tokens = range(k+1)
        slots = list(product(range(k), tokens))
        def trace(layout):
            # Choose the next list and slot from the answers so far.
            todo, seen = slots[:], set()
            while todo:
                i, j = todo.pop((1+sum(a+b for a, b in seen)) % len(todo))
                t = layout[i][j]
                seen.add((i, t))
                if t == 0:
                    break
            return seen
        trails = {layout: trace(layout) for layout in product(permutations(tokens), repeat=k)}
        count = hits = 0
        for layout, path in trails.items():
            count += len(path)
            for i in range(k):
                if (i, 0) in path:
                    hits += 1
                    for u in tokens:
                        alt = list(layout)
                        alt[i] = tuple(u if t == 0 else 0 if t == u else t for t in layout[i])
                        assert (i, u) in path or (i, u) in trails[tuple(alt)]
        assert (k+2)*hits <= 2*count


if __name__ == "__main__":
    for p, q in product((2, 3), repeat=2):
        check_sites(cover_graph, p, q, 1)
        check_sites(recognition_graph, p, q, 0)
        check_twins(p, q)
    for k in (1, 2, 3, 5, 8):
        check_stair(k)
    check_layouts()
    print("Site matrices, sorted lists, staircase switches and permutation bounds passed.")
