"""Independent exact checks generated from directed graphs and originating weights."""

from __future__ import annotations

import importlib.util
import json
import random
import sys
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

module_path = Path(__file__).resolve().parents[1] / "algorithm" / "reconstruct.py"
spec = importlib.util.spec_from_file_location("tom_reconstruct", module_path)
assert spec and spec.loader
module = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = module
spec.loader.exec_module(module)
reconstruct = module.reconstruct


def grid(m: int, n: int, zero_top: bool = False):
    vertices = list(product(range(m + 1), range(n + 1)))
    edges = {
        (v, w)
        for v in vertices
        for w in vertices
        if (w[0] == v[0] + 1 and w[1] == v[1]) or (w[0] == v[0] and w[1] == v[1] + 1)
    }
    h = {v: Q(1 + ((7 * v[0] + 3 * v[1]) % 5), 1) for v in vertices}
    h[(0, 0)] = Q(0)
    if zero_top:
        h[(m, n)] = Q(0)
    return vertices, edges, h, (0, 0)


def diamonds(k: int, zero_last: bool = False):
    vertices = [0]
    edges = set()
    last = 0
    for _ in range(k):
        a, b, c = len(vertices), len(vertices) + 1, len(vertices) + 2
        vertices += [a, b, c]
        edges |= {(last, a), (last, b), (a, c), (b, c)}
        last = c
    h = {v: Q(1 + v % 5) for v in vertices}
    h[0] = Q(0)
    if zero_last:
        h[last] = Q(0)
    return vertices, edges, h, 0


def tree(k: int):
    vertices = list(range(k))
    edges = {((v - 1) // 3, v) for v in vertices[1:]}
    h = {v: Q(1 + v % 4) for v in vertices}
    h[0] = Q(0)
    return vertices, edges, h, 0


def source(case, extra=()):
    vertices, edges, origins, root = case
    incoming = {v: {p for p, c in edges if c == v} for v in vertices}
    outgoing = {v: {c for p, c in edges if p == v} for v in vertices}
    ancestors = {v: {v} for v in vertices}
    changed = True
    while changed:
        changed = False
        for p, c in edges:
            new = ancestors[p] - ancestors[c]
            if new:
                ancestors[c] |= new
                changed = True
    assert all(root in ancestors[v] for v in vertices)
    assert not incoming[root]
    assert origins[root] == 0
    assert all(origins[v] >= 0 for v in vertices)
    for v in vertices:
        assert all(
            not any(
                p != w != v and p in ancestors[w] and w in ancestors[v]
                for w in vertices
            )
            for p in incoming[v]
        ), "Arcs must be covers"
        if v != root:
            assert len(incoming[v]) in (1, 2)
            if len(incoming[v]) == 1:
                assert origins[v] > 0
            else:
                assert all(origins[p] > 0 for p in incoming[v])
    meet = {}
    for a, b in product(vertices, repeat=2):
        common = ancestors[a] & ancestors[b]
        maxima = [v for v in common if common <= ancestors[v]]
        assert len(maxima) == 1
        meet[a, b] = maxima[0]
    for a, b, c in product(vertices, repeat=3):
        assert meet[meet[a, b], c] in (meet[a, b], meet[a, c], meet[b, c])
    observed = [v for v in vertices if v == root or len(outgoing[v]) <= 1 or v in extra]
    # The data are built from source ancestor symmetric differences, independent
    # of the rooted overlap formulas used in the reconstruction.
    exact = [
        [sum((origins[v] for v in ancestors[a] ^ ancestors[b]), Q(0)) for b in observed]
        for a in observed
    ]
    heights = {v: sum((origins[u] for u in ancestors[v]), Q(0)) for v in vertices}
    gap = min((w for w in origins.values() if w > 0), default=Q(1))
    return observed, exact, heights, gap, incoming, ancestors, meet


def verify_graph(case, seed: int, extra=()):
    vertices, edges, origins, root = case
    observed, exact, heights, gap, incoming, ancestors, meet = source(case, extra)
    rng = random.Random(seed)
    for epsilon in (Q(0), gap / 7, gap * Q(999, 4000)):
        for mode in range(4):
            noisy = [row[:] for row in exact]
            for i, j in combinations(range(len(observed)), 2):
                sign = (
                    (-1 if (i + j) % 2 else 1) if mode == 0 else rng.choice((-1, 0, 1))
                )
                err = (
                    epsilon * sign
                    if mode != 2
                    else epsilon * Q(rng.randint(-10, 10), 10)
                )
                noisy[i][j] += err
                noisy[j][i] += err
            if mode == 3:
                for i in range(len(observed)):
                    for j in range(i, len(observed)):
                        noisy[i][j] = exact[i][j] + epsilon * rng.choice((-1, 1))
            result = reconstruct(noisy, observed.index(root), epsilon)
            decode = [meet[observed[a], observed[b]] for a, b in result.representatives]
            assert len(decode) == len(set(decode)) == len(vertices)
            assert set(decode) == set(vertices)
            assert {(decode[p], decode[c]) for p, c in result.edges} == edges
            assert all(
                decode[result.observed_vertices[i]] == v for i, v in enumerate(observed)
            )
            for i, v in enumerate(decode):
                assert abs(result.heights[i] - heights[v]) <= 3 * epsilon / 2
                bound = (2 if len(incoming[v]) == 1 else 3) * epsilon
                assert abs(result.origins[i] - origins[v]) <= bound
                assert abs(result.raw_origins[i] - origins[v]) <= bound
                if 6 * epsilon < gap:
                    assert (result.origins[i] > 3 * epsilon) == (origins[v] > 0)
                if origins[v] > 0:
                    assert result.origins[i] > 0
                for j, w in enumerate(decode):
                    assert result.ancestors[i][j] == (v in ancestors[w])
            for a, b in product(range(len(observed)), repeat=2):
                assert (
                    decode[result.candidate_classes[a, b]]
                    == meet[observed[a], observed[b]]
                )


def intervals(n):
    root = (-1, n)
    nonroot = [(i, j) for i in range(n) for j in range(i, n)]
    vertices = [root] + nonroot
    edges = {(root, (0, n - 1))} if n else set()
    for i, j in nonroot:
        if i < j:
            edges.update({((i, j), (i + 1, j)), ((i, j), (i, j - 1))})
    return vertices, edges, {v: Q(v != root) for v in vertices}, root


def star():
    return (
        list("rtabc"),
        {tuple(e) for e in ["rt", "ta", "tb", "tc"]},
        dict(zip("rtabc", map(Q, [0, 5, 8, 8, 8]))),
        "r",
    )


def refined():
    return (
        list("rtvabc"),
        {tuple(e) for e in ["rt", "tv", "va", "vb", "tc"]},
        dict(zip("rtvabc", map(Q, [0, 4, 4, 7, 7, 7]))),
        "r",
    )


def reticulate(alt):
    vertices = list("rzpqcdvstjikyu")
    edges = {
        tuple(e)
        for e in [
            "rz",
            "zp",
            "zq",
            "pc",
            "qd",
            "pv",
            "qv",
            "vs",
            "vt",
            "sj",
            "tj",
            "si",
            "ci",
            "ik",
            "dk",
            "iy",
            "jy",
            "tu",
        ]
    }
    values = (
        [0, 13, 9, 9, 14, 14, 6, 11, 8, 14, 10, 12, 12, 13]
        if alt
        else [0, 12, 12, 12, 12, 12, 0, 12, 12, 12, 12, 12, 12, 12]
    )
    return vertices, edges, dict(zip(vertices, map(Q, values))), "r"


def common_data(first, second, margin):
    labels, x, _, m, *_ = source(first)
    other, y, _, n, *_ = source(second)
    assert labels == other and min(m, n) == margin
    data = [[(i + j) / 2 for i, j in zip(a, b)] for a, b in zip(x, y)]
    for exact in (x, y):
        assert max(abs(i - j) for a, b in zip(data, exact) for i, j in zip(a, b)) == 1
    for i, j, k in product(range(len(data)), repeat=3):
        assert data[i][j] <= data[i][k] + data[k][j]
    return labels, data


def witnesses():
    labels, data = common_data(star(), refined(), 4)
    assert labels == list("rabc")
    assert data == [[0, 14, 14, 12], [14, 0, 15, 17], [14, 15, 0, 17], [12, 17, 17, 0]]
    first, second = reticulate(False), reticulate(True)
    labels, data = common_data(first, second, 6)
    example = json.loads(Path(__file__).with_name("hybrid.json").read_text())
    assert labels == example["labels"] and data == example["distances"]
    result = reconstruct(data, labels.index("r"), Q(1))
    regular = result.candidate_classes[labels.index("j"), labels.index("u")]
    hybrid = result.candidate_classes[labels.index("k"), labels.index("u")]
    for graph in (first, second):
        labels, _, height, _, _, _, meet = source(graph)
        weights = graph[2]
        decode = [meet[labels[a], labels[b]] for a, b in result.representatives]
        assert {(decode[p], decode[q]) for p, q in result.edges} == graph[1]
        assert decode[regular] == "t" and decode[hybrid] == "v"
        assert abs(result.origins[hybrid] - weights["v"]) == 3
        assert abs(result.origins[regular] - weights["t"]) == 2
        assert abs(result.heights[regular] - height["t"]) == Q(3, 2)


def main():
    witnesses()
    cases = [
        grid(m, n, zero)
        for m in range(1, 5)
        for n in range(1, 5)
        for zero in (False, True)
    ]
    cases += [diamonds(k, zero) for k in range(1, 7) for zero in (False, True)]
    cases += [tree(k) for k in (1, 2, 3, 4, 8, 16, 31, 50)]
    cases += [star(), refined(), reticulate(False), reticulate(True)]
    for n in range(10):
        case = intervals(n)
        assert len(case[0]) == 1 + n * (n + 1) // 2
        assert len(source(case)[0]) == n + 1
        cases.append(case)
    for i, case in enumerate(cases):
        verify_graph(case, 20261129 + i)
    for i, case in enumerate((intervals(4), star(), grid(3, 2), reticulate(False))):
        vertices, edges, weights, root = case
        verify_graph((vertices[::-1], edges, weights, root), 20261228 + i, vertices)
    print("Verified graph assumptions, reconstruction and sharp error bounds.")
    print("Verified shared observations at the topology and support endpoints.")


if __name__ == "__main__":
    main()
