"""Check labelled DAG generation, coupled images and continuous score certificates."""

from dataclasses import replace
from fractions import Fraction as F
from itertools import combinations, permutations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from forests import branched
from quartets import Parent, QuartetOracle, grid_search, likelihood
from search import Box, compare_images, search, verify
from topologies import binary_topologies, panel


def iso_code(graph, n):
    """Minimize the labelled edge set over all internal names, in any order."""
    inner = tuple(range(1, len(graph) - n))
    def key(names):
        p = dict(zip(inner, names, strict=True))
        return tuple(sorted((p.get(i, i), p.get(j, j))
                            for j, row in enumerate(graph) for i in row))
    return min(map(key, permutations(inner)))


def small():
    """Build simple three-tip, one-hybrid digraphs, then test degrees and acyclicity."""
    possible = range(4)
    sets = [list(combinations(set(possible) - {v}, 2 if v == 3 else 1))
            for v in range(1, 7)]
    for edges in product(*sets):
        if tuple(sum(i in row for row in edges) for i in possible) != (2, 2, 2, 1):
            continue
        seen = {0}
        while len(seen) < 7:
            more = {i for i, row in enumerate(edges, 1) if seen.issuperset(row)} - seen
            if not more:
                break
            seen.update(more)
        else:
            yield ((), *edges)


def topology_check():
    small_codes = [iso_code(graph, 3) for graph in binary_topologies(3, 1)]
    assert len(small_codes) == len(set(small_codes))
    assert set(small_codes) == {iso_code(graph, 3) for graph in small()}

    def candidates():
        for shape in panel(4, 2):
            children = [0] * len(shape)
            for j, row in enumerate(shape):
                assert len(set(row)) == len(row)
                for i in row:
                    assert i < j
                    children[i] += 1
            assert children[-4:] == [0] * 4 and children[0] == 2
            assert all(len(row) + d == 3 for row, d in zip(shape[1:-4], children[1:-4], strict=True))
            parents = tuple(tuple(Parent(i, F(1, 2), F(1, len(row))) for i in row) for row in shape)
            yield shape, QuartetOracle(parents).table(range(len(shape) - 4, len(shape)))

    q = (0, 1, 2, 3)
    fit = grid_search(candidates(), {q: (4, 1, 1)})
    ideal = (F(2, 3), F(1, 6), F(1, 6))
    assert fit.value == F(4, 729)
    assert fit.fitted_signatures == {(ideal,): fit.winners}
    assert len(fit.winners) == 96 and len(fit.image_classes) == 414


def coupling():
    q, r = (0, 1, 2, 3), (0, 1, 2, 4)
    a, b = (1, 0, 0), (0, 1, 0)
    diagonal = [{q: x, r: x} for x in (a, b)]
    crossed = [{q: x, r: y} for x, y in [(a, b), (b, a)]]
    data = [("D", p) for p in diagonal] + [("X", p) for p in crossed]
    data += [("T", p) for p in reversed(diagonal)] + [("F", diagonal[0])]
    fit = grid_search(data, {q: a, r: a})
    assert fit.value == 1 and fit.winners == {"D", "T", "F"}
    assert fit.fitted_signatures == {(a, a): fit.winners}
    assert {frozenset(t) for t in fit.image_classes} == set(map(frozenset, ("DT", "X", "F")))
    fit = grid_search(data, {q: a, r: b})
    assert fit.winners == {"X"}

    # Distinct tables can tie even when no label has the same image.
    u, v = (F(2, 3), F(1, 3), 0), (F(1, 3), F(2, 3), 0)
    panel = [("L", {q: u}), ("R", {q: v}), ("U", {q: u}), ("U", {q: v})]
    fit = grid_search(panel, {q: (1, 1, 0)})
    assert fit.value == F(2, 9)
    assert fit.fitted_signatures == {(u,): {"L", "U"}, (v,): {"R", "U"}}
    assert fit.winners == {"L", "R", "U"}
    impossible = grid_search(panel, {q: (0, 0, 1)})
    assert impossible.value == 0 and impossible.fitted_signatures == fit.fitted_signatures


def continuous():
    parents, tips = branched()
    shape = tuple(tuple(e.vertex for e in row) for row in parents)
    z = {(v, j): e.survival for v, row in enumerate(parents) for j, e in enumerate(row)}
    z[13, 0] = (F(2, 5), F(3, 5))
    gamma = {7: (F(1, 5), F(3, 10)), 9: F(2, 5)}
    a, b = (Box.create(shape, tips, z, gamma, common=mode) for mode in (False, True))
    counts = {(0, 1, 4, 5): (0, 1, 0), (0, 2, 4, 5): (0, 0, 1)}
    assert compare_images(a, b, counts, F(1, 16)) == ("disjoint", None)
    assert compare_images(a, a, counts, F(1, 16)) == ("overlap", a.tables(counts)[1])
    assert compare_images(a, a.children()[0], counts, 1) == ("unresolved", None)
    for mode, box in enumerate((a, b)):
        lo, center, hi = box.tables(counts)
        assert box.endpoint() == parents
        for i, j in product(range(5), repeat=2):
            zp = {**z, (13, 0): F(2, 5) + F(i, 20)}
            weights = {**gamma, 7: F(1, 5) + F(j, 40)}
            point = Box.create(shape, tips, zp, weights, common=bool(mode))
            left, exact, right = point.tables(counts)
            assert left == exact == right
            assert all(lo[q][k] <= exact[q][k] <= hi[q][k] for q in counts for k in range(3))
            if not mode:
                t, x = zp[13, 0], weights[7]
                u, v = (t * (1 + 38*x - 31*x**2) / 48, t * (8 + 31*x - 31*x**2) / 48)
                assert list(exact.values()) == [(1 - 2*w, w, w) for w in (u, v)]
                assert v - u == 7*t*(1-x)/48 > 0
            if i == j == 2:
                assert center == exact
    candidates = [("A", a), ("B", b)]
    eps = F(1, 10000)
    cert = search(candidates, counts, eps)
    assert cert.possible == cert.guaranteed == {"A"}
    assert cert.lower <= cert.upper <= cert.lower + eps
    assert cert.lower >= max(likelihood(box.tables(counts)[1], counts) for _, box in candidates)
    assert verify(candidates, counts, eps, cert)
    for bad in (replace(cert, upper=cert.upper+1), replace(cert, frontier=cert.frontier[1:]),
                replace(cert, guaranteed=frozenset()), replace(cert, lower=cert.lower/2)):
        assert not verify(candidates, counts, eps, bad)
    united = [("U", a), ("U", b), ("B", b)]
    cert = search(united, counts, eps)
    assert verify(united, counts, eps, cert) and cert.guaranteed == {"U"}

    # A gene tree with cherries AB and CE1 induces AB|E1E2 and AE2|CE1.
    altered = list(tips)
    altered[1], altered[2] = altered[2], altered[1]
    swapped = replace(a, samples=tuple(altered))
    candidates = [("original", a), ("swapped", swapped)]
    counts = {(0, 1, 4, 5): (1, 0, 0), (0, 2, 4, 5): (0, 0, 1)}
    assert compare_images(a, swapped, counts, F(1, 16)) == ("disjoint", None)
    eps = F(1, 1000)
    cert = search(candidates, counts, eps)
    assert verify(candidates, counts, eps, cert)
    assert cert.possible == cert.guaranteed == {"original"}
    assert F("0.1377") < cert.lower <= cert.upper < F("0.1388")
    assert max(n.upper for n in cert.frontier if n.root == 1) < F("0.124")


def check():
    topology_check()
    coupling()
    continuous()


if __name__ == "__main__":
    check()
    print("Panel generation, finite signatures and continuous certificates pass.")
