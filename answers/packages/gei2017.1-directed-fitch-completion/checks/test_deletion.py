"""Compare branching, layout costs and Lean with independent tree witnesses."""

import argparse
from itertools import combinations, permutations, product
from pathlib import Path
import subprocess

from deletion import closure, conflicts, delete, layout_instance, layout_graph
from independent_audit import graph_edges, tree_graphs


def check_certificate(paths, marks, arcs):
    def prefix(a, b):
        return b[:len(a)] == a
    for x, a in enumerate(paths):
        for y, b in enumerate(paths):
            assert x == y or not prefix(a, b)
            marked = any(prefix(m, b) and not prefix(m, a) for m in marks)
            assert ((x, y) in arcs) == marked


def check_digraphs():
    for n in range(5):
        graphs = tree_graphs(n)[0] if n else {0}
        for mask in range(1 << (n*(n-1))):
            arcs = graph_edges(n, mask)
            missing = tuple(sum(1 << y for y in range(n) if (x, y) not in arcs)
                            for x in range(n))
            forest = missing == closure(missing) and next(conflicts(missing), None) is None
            assert forest == (mask in graphs)
            feasible = [g for g in graphs if not g & ~mask]
            optimum = mask.bit_count() - max(g.bit_count() for g in feasible)
            if optimum:
                assert delete(n, arcs, optimum - 1) is None
            edges, paths, marks = delete(n, arcs, optimum)
            assert edges <= arcs and len(arcs - edges) == optimum
            check_certificate(paths, marks, edges)
            rows = closure(missing)
            if all(rows[x] >> y & 1 or rows[y] >> x & 1 for x, y in arcs):
                assert all(graph_edges(n, g) <= edges for g in feasible)


def check_layouts(n, demand):
    size, arcs, fixed = layout_instance(n, demand)
    assert all((x, y) in arcs or (y, x) in arcs for x, y in combinations(range(size), 2))
    best = len(arcs)
    for p in permutations(range(n)):
        length = sum(max(0, p[j]-p[i]) for i, j in demand)
        if all((j, i) in demand for i, j in demand):
            assert length == sum(abs(p[j]-p[i]) for i, j in demand if i < j)
        edges = layout_graph(p, demand)
        assert edges <= arcs and len(arcs - edges) == fixed + length
        best = min(best, fixed + length)
        kept, paths, marks = delete(size, edges, 0)
        assert kept == edges
        check_certificate(paths, marks, edges)
    if best:
        assert delete(size, arcs, best-1) is None
    kept, paths, marks = delete(size, arcs, best)
    assert kept <= arcs and len(arcs - kept) == best
    check_certificate(paths, marks, kept)


def check_lean():
    n = 3
    demand = {(0, 1), (1, 0), (1, 2), (2, 1)}
    size, arcs, fixed = layout_instance(n, demand)

    def rows(edges):
        return ["".join(str(int((i, j) in edges)) for j in range(size)) for i in range(size)]

    expected = rows(arcs)
    for p in [(0, 1, 2), (1, 0, 2)]:
        expected.extend(rows(layout_graph(p, demand)))
        length = sum(abs(p[j]-p[i]) for i, j in demand if i < j)
        expected.append(f"{fixed} {length}")
    cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunLayout.lean"]
    observed = subprocess.check_output(cmd, text=True, cwd=Path(__file__).resolve().parents[1]/"lean")
    assert observed.splitlines() == expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    args = parser.parse_args()
    check_digraphs()
    for n in range(5):
        pairs = list(combinations(range(n), 2))
        for selected in product((False, True), repeat=len(pairs)):
            demand = {a for pair, yes in zip(pairs, selected) if yes for a in (pair, pair[::-1])}
            check_layouts(n, demand)
    for mask in range(1 << 6):
        check_layouts(3, graph_edges(3, mask))
    print("PASS exhaustive deletion thresholds, tree certificates and layout costs")
    if args.lean:
        check_lean()
        print("PASS Lean input, layout graphs and costs")


if __name__ == "__main__":
    main()
