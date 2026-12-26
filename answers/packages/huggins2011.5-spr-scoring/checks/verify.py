"""Rebuild directed regrafts, compare TBR with all pairs, and check local minima."""

import sys
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from spr import (
    Sweep,
    add_leaf,
    all_moves,
    apply,
    apply_tbr,
    couple,
    cut,
    descend,
    distances,
    edges,
    link,
    radix,
    rooted,
    score,
)


def trees(n):
    start = {}
    for i in range(3):
        link(start, i, n)
    result = [start]
    for k in range(3, n):
        result = [
            add_leaf(t, k, n + k - 2, e) for t in result for e in sorted(edges(t))
        ]
    return result


def verify():
    rng = Random(45)
    moves = 0
    for n in range(4, 8):
        all_t = trees(n)
        for T in all_t if n <= 6 else rng.sample(all_t, 12):
            profile = [distances(U, n) for U in rng.sample(all_t, 3)]
            A = {
                ij: sum(k * D[ij] for k, D in enumerate(profile, start=1))
                for ij in profile[0]
            }
            W = 6
            nni = set()
            for m, v, is_nni, same in all_moves(T, n, W, A):
                U = apply(T, m)
                assert v == score(U, n, W, A)
                if is_nni:
                    nni.add(tuple(sorted(distances(U, n).items())))
                if same:
                    assert distances(U, n) == distances(T, n)
                moves += 1
            assert len(nni) == 2 * (n - 3)
    print("explicitly rebuilt and checked", moves, "moves")


def witness():
    import json

    fixture = json.loads(Path(__file__).with_name("witness.json").read_text())
    n = fixture["n"]

    def unpack(E):
        T = {}
        for i, j in E:
            link(T, i, j)
        return T

    T = unpack(fixture["start"])
    profile = [distances(unpack(E), n) for E in fixture["profile"]]
    A = {ij: sum(D[ij] for D in profile) for ij in profile[0]}
    W = len(profile)
    C = sum(d * d for D in profile for d in D.values())
    curr = score(T, n, W, A) + C
    nni = []
    spr = []
    for m, v, local, same in all_moves(T, n, W, A):
        if not same:
            spr.append(v + C)
        if local:
            nni.append(v + C)
    assert min(spr) < curr < min(nni)
    assert [curr, min(nni), min(spr)] == fixture["totals"]
    for mode in ("NNI", "SPR", "TBR"):
        _, v, h = descend(T, n, W, A, mode)
        assert not h if mode == "NNI" else bool(h)
        assert v + C == (32 if mode == "NNI" else 16)
        print(mode, "steps", len(h), "final total", v + C)
    print("start, best NNI, best SPR", fixture["totals"])


def pack(tree, n):
    return tuple(distances(tree, n).values())


def independent(tree, n, s, t):
    if t < n:
        return {None: 0}
    # Suppress t, enumerate actual target edges, and measure changed heights.
    _, b, _ = cut(tree, s, t)
    d = rooted(tree, t)[2]

    def shift(edge):
        new = apply(tree, (s, t, edge))
        g = rooted(new, t)[2]
        return sum(g[i] - d[i] for i in b if i < n)

    return {e: shift(e) for e in edges(b)}


def compare(tree, n, w, a):
    scan = Sweep(tree, n, w, a)
    best = None
    all_spr = set()
    all_tbr = set()
    for s, t in edges(tree):
        left = independent(tree, n, t, s)
        right = independent(tree, n, s, t)
        for x, y, rows in [(t, s, left), (s, t, right)]:
            assert rows == {f: m for m, _, f, _, _ in scan.targets(x, y)}
        for e, y in left.items():
            for f, x in right.items():
                u = apply_tbr(tree, (s, t, e, f))
                assert set(u) == set(tree)
                assert all(len(u[j]) == (1 if j < n else 3) for j in u)
                actual = score(u, n, w, a)
                l = scan.base if e is None else score(apply(tree, (t, s, e)), n, w, a)
                r = scan.base if f is None else score(apply(tree, (s, t, f)), n, w, a)
                assert actual == l + r - scan.base + 2 * w * x * y
                all_tbr.add(pack(u, n))
                key = (actual, s, t, x, y, e, f)
                if best is None or key < best:
                    best = key
    value, s, t, x, y, e, f = best
    m, v = scan.best_tbr()
    assert m == (s, t, e, f) and v == value
    assert score(apply_tbr(tree, m), n, w, a) == value
    for m, v, _, _ in scan.spr():
        u = apply(tree, m)
        assert v == score(u, n, w, a)
        all_spr.add(pack(u, n))
    assert all_spr <= all_tbr
    assert len(all_spr) == 1 + 2 * (n - 3) * (2 * n - 7)
    assert (
        n > 7 or min(v for _, v, _, _ in scan.spr()) < scan.base or value == scan.base
    )


def check_coupling():
    from fractions import Fraction

    rng = Random(503)
    for n in range(3, 10):
        if n <= 6:
            cases = trees(n)
        else:
            cases = []
            for _ in range(10):
                u = {}
                for i in range(3):
                    link(u, i, n)
                for k in range(3, n):
                    u = add_leaf(u, k, n + k - 2, rng.choice(sorted(edges(u))))
                cases.append(u)
        for tree in cases:
            a = {ij: rng.randrange(-10, 100) for ij in distances(tree, n)}
            compare(tree, n, 7, a)
    n = 11
    for _ in range(150):
        w = Fraction(rng.randrange(1, 8), rng.randrange(1, 8))

        def rows():
            return [
                (rng.randrange(1 - n * n, n * n), rng.randrange(-5, 6), j)
                for j in range(n)
            ]

        l, r = rows(), rows()

        def order(l):
            return radix([(y, p, e, False, False) for y, p, e in l], n)

        assert couple(order(l), order(r), w, 0) == min(
            (p + q + 2 * w * x * y, x, y, e, f) for y, p, e in l for x, q, f in r
        )
    print("Height sums and coupled optima agree with exhaustive enumeration.")


def map_barrier():
    from benchmark import parse

    n = 8

    def read(s):
        return parse(s, n)

    start = read("((1,2),(3,4),(5,(6,(7,8))))")
    target = read("(1,(2,(3,4)),((5,6),(7,8)))")
    data = [
        start,
        start,
        read("(1,(4,(2,3)),((5,6),(7,8)))"),
        read("(1,(3,(2,4)),((5,6),(7,8)))"),
        read("((2,(3,4)),(1,6),(5,(7,8)))"),
    ]
    rows = [distances(t, n) for t in data]
    assert len({pack(t, n) for t in data}) == 4
    w = len(rows)
    a = {p: sum(r[p] for r in rows) for p in rows[0]}
    c = sum(d * d for r in rows for d in r.values())
    compare(start, n, w, a)
    assert score(start, n, w, a) + c == 107
    assert min(v + c for _, v, _, same in all_moves(start, n, w, a) if not same) == 108
    chosen, v, h = descend(start, n, w, a, "TBR")
    assert v + c == 103 and len(h) == 1 and pack(chosen, n) == pack(target, n)
    candidates = {pack(t, n) for t in trees(n)}
    assert len(candidates) == 10395
    results = sorted(
        (sum((x - y) ** 2 for r in rows for x, y in zip(vec, r.values())), vec)
        for vec in candidates
    )
    assert results[0] == (103, pack(target, n)) and results[1] == (107, pack(start, n))
    print(
        "The MAP tree costs 107, the best proper SPR costs 108, and TBR reaches the unique minimum 103."
    )


if __name__ == "__main__":
    verify()
    witness()
    check_coupling()
    map_barrier()
