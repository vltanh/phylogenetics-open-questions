"""Independent tree surgery, network incidences and exact retention tests."""

from collections import Counter
from fractions import Fraction
from io import StringIO
from itertools import combinations, product
import json
from pathlib import Path
import sys
import subprocess

import verify

ALG = Path(__file__).resolve().parents[1] / "algorithm"
sys.path.insert(0, str(ALG))
import summary as api


def rejects(fun, *args):
    try:
        fun(*args)
    except ValueError:
        return
    raise AssertionError(args)


def shapes(n):
    if n == 1:
        yield None
    for k in range(1, n):
        yield from product(shapes(k), shapes(n-k))


def label(shape):
    children = {}

    def visit(s):
        sons = [visit(c) for c in s] if s else []
        i = str(len(children))
        children[i] = sons
        return i

    return visit(shape), children


def descendants(c, x):
    return {x}.union(*(descendants(c, y) for y in c[x]))


def surgery(root, c, moves):
    """Detach selected roots, then splice a new fork above each destination."""
    branches = {x: list(sons) for x, sons in c.items()}
    branches[None] = [root]
    parent = {x: p for p, sons in branches.items() for x in sons}
    removed = set()
    for x, _ in moves:
        group = descendants(c, x)
        if removed & group:
            return None
        removed.update(group)
    if any(y in removed for _, y in moves):
        return None
    for x, _ in moves:
        branches[parent[x]].remove(x)
    for i, (x, y) in enumerate(moves):
        p = parent[y]
        branches[p][branches[p].index(y)] = i
        branches[i] = [y, x]
        parent[y] = i

    def collapse(x):
        if x in c and not c[x]:
            return x
        surviving = [w for y in branches[x] if (w := collapse(y)) is not None]
        if len(surviving) < 2:
            return next(iter(surviving), None)
        return tuple(surviving)

    return collapse(None)


def check_graph(net):
    gates, stem = net["gates"], net["stem"]
    c = net["children"]
    n, m = len(net["terminals"]), len(net["moves"])
    assert len(gates) + 3 == 5*n + 2*m
    assert sum(len(g) == 3 for g in gates) + 1 == n + m
    visited = {stem}
    deg, support = Counter(), Counter()
    for v, p, *others in gates:
        assert v not in visited and p in visited
        assert len(others) == int(v.startswith(("H:", "M:")))
        assert all(q in visited and q != p for q in others)
        support[p] += 1
        deg[p] += 1
        deg.update(others)
        visited.add(v)
    assert deg[stem] == support[stem] == 1
    for g in gates:
        x = g[0]
        if x in net["terminals"]:
            assert deg[x] == support[x] == 0
        elif x.startswith("U:"):
            assert deg[x] == support[x] == (2 if c[x[2:]] else 1)
        else:
            assert support[x] == 1
            assert deg[x] == (1 if len(g) == 3 else 2)


def test_shapes():
    for n in range(1, 6):
        for tree in shapes(n):
            root, c = label(tree)
            proposals = [(x, y) for x in c for y in c if y not in descendants(c, x)]
            net = api.build(root, c, {}, [(x, y, "1/8") for x, y in proposals], "1/8")
            check_graph(net)
            indices = range(len(proposals))
            for k in range(3 if n == 5 else 4):
                for ids in combinations(indices, k):
                    moves = [proposals[i] for i in ids]
                    desired = surgery(root, c, moves)
                    if desired is None:
                        rejects(api.displayed, net, ids)
                    else:
                        assert api.displayed(net, ids) == desired, (tree, moves)
    print("PASS ordered shapes, all legal singles, compatible batches and conflicts")


def test_maple():
    root, c = api.newick((ALG / "example.nwk").read_text())
    with (ALG / "example.tsv").open() as f:
        current, moves = api.maple(f)
    net = api.build(root, c, current, moves, "0.1", True)
    check_graph(net)
    net = json.loads(json.dumps(net))
    assert net["moves"][0] == dict(clade="y", destination="a", support="6/25", backbone="17/25")
    assert api.witness(net, [0]) == {"M:y", "H:0"}
    assert api.displayed(net, [1]) == (("c", ("a", "b")), "d")
    assert api.displayed(net, [2, 3]) == (("c", "a"), ("d", "b"))
    rejects(api.displayed, net, [0, 1])
    rejects(api.displayed, net, [-1])
    rejects(api.displayed, net, [4])
    eq = [("a", "c", "0.7")]
    assert not api.build(root, c, current, eq, "0.7", True)["moves"]
    assert len(api.build(root, c, current, eq, "0.7")["moves"]) == 1
    assert not api.build(root, c, current, eq, "0.70000000000000001")["moves"]
    dup = api.build(root, c, current, eq*2, "0.7")
    assert api.displayed(dup, [0]) == api.displayed(dup, [1])
    rejects(api.displayed, dup, [0, 1])
    rejects(api.build, root, c, {}, eq, ".1", True)
    for x, y in (("r", "d"), ("a", "a"), ("x", "b"), ("?", "d"), ("a", "?")):
        rejects(api.build, root, c, {}, [(x, y, "1")], ".1")
    for value in ("0", "-.1", "1.1", "NaN", "x", "1/0"):
        rejects(api.build, root, c, current, eq, value)
    for text in ("", "(a,,b)x;", "(a,b)x", "(a,b);", "(a,b)a;", "(a,b,c)x;",
                 "(a)x;", "a;b;", "((a,b)x,c)r:[x];", "(a,b)x,;"):
        rejects(api.newick, text)
    quoted = "('a''b':1e-8[&x],c:0)D;"
    assert api.newick(quoted)[0] == "D"
    assert api.tree_text(api.displayed(api.build(*api.newick(quoted), {}, [], "1"))) == (
        "('a''b','c');")
    rejects(api.maple, StringIO("strain\tsupport\tsupportTo\na\t1\tbad"))
    print("PASS reverse MAPLE annotations, thresholds, cycle, duplicates and invalid input")


def test_large():
    k = 9
    c = {"z": []}
    moves, root = [], "z"
    for i in range(k):
        a, b, d, u, v, w = [s + str(i) for s in "abduvw"]
        c.update({a: [], b: [], d: [], u: [a, b], v: [u, d], w: [v, root]})
        moves.append((a, d, "1/3"))
        root = w
    net = api.build(root, c, {}, moves, "1/4")
    check_graph(net)
    assert len({api.displayed(net, ids) for j in range(k+1)
                for ids in combinations(range(k), j)}) == 2**k
    n = 3000
    text = "(" * n + "z" + "".join(f",t{i})f{i}" for i in range(n)) + ";"
    root, c = api.newick(text)
    net = api.build(root, c, {}, [("f1", "f2999", "0.1")], "0.1")
    check_graph(net)
    assert api.tree_text(api.displayed(net, [0])).count(",") == n
    print("PASS distinct triple products and deep backbone")


def test_retention():
    retain = verify.retain
    for n in range(4):
        for bits in product([0, 1], repeat=n*n):
            adjacency = [{j for j in range(n) if bits[i*n+j]} for i in range(n)]
            w = [Fraction(i, i+1) for i in range(n)]
            selected, value, components = retain.maximum_retention(adjacency, w)
            assert retain.is_acyclic(adjacency, selected)
            assert sum((w[i] for i in selected), Fraction(0)) == value
            assert value == verify.brute_weight(adjacency, w)
            reachable = [row | {i} for i, row in enumerate(adjacency)]
            for k in range(n):
                for row in reachable:
                    if k in row:
                        row.update(reachable[k])
            for i in range(n):
                assert [set(c) for c in components if i in c] == [
                    {j for j in reachable[i] if i in reachable[j]}]
    for edges in ([], [(0, 1), (1, 0)], [(0, 1), (2, 1)], [(0, 1), (0, 1)],
                  [(0, 1), (2, 3), (3, 2)]):
        rejects(retain.tree_intervals, edges)
    example = json.loads((ALG / "example.json").read_text())
    result = json.loads((ALG.parent / "checks/results.json").read_text())
    assert retain.solve_document(example) == result["three_cycle_result"]
    rejects(retain.maximum_retention, [set()], [-1])
    rejects(retain.maximum_retention, [], [1])
    print("PASS induced SCC masks, self-loops, empty inputs and weighted optima")


def compare_lean():
    tree = api.newick((ALG / "example.nwk").read_text())
    with (ALG / "example.tsv").open() as f:
        net = api.build(*tree, *api.maple(f), "0.1", True)
    actual = subprocess.check_output(
        ["lake", "env", "lean", "--run", "scripts/RunSummary.lean"],
        cwd=ALG.parent / "lean", text=True).splitlines()
    rows = [" ".join(gate) for gate in net["gates"]]
    for ids in [[], [0], [1], [2], [3], [2, 3]]:
        view = api.tree_text(api.displayed(net, ids))
        rows.extend([view, view])
    assert actual == rows
    print("PASS Lean gate table, circuit readout and direct SPR against MAPLE fixture")


if __name__ == "__main__":
    test_maple()
    test_shapes()
    test_large()
    test_retention()
    if '--lean' in sys.argv:
        compare_lean()
