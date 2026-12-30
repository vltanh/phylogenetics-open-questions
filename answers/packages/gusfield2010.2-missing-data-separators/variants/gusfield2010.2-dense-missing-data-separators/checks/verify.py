#!/usr/bin/env python3
"""Independent checks from literal partial matrices, without using graph formulas.

Default: enumerate every candidate separator on small inputs, compare the full
minimal s-t family, and check the tree/missingness construction on larger inputs.
This checks examples, not the all-parameter proof.  No Lean invocation is made.
"""
from itertools import combinations, product
import json


def instance(q, r):
    core = ["s", "t"] + [f"{b}{i}" for i in range(q) for b in "ab"]
    markers = [f"z{j}" for j in range(r)]
    cols = core + markers
    rows, labels = [], []
    for i in range(q):
        for phase, endpoints in enumerate((("s", f"a{i}"),
                                           (f"a{i}", f"b{i}"),
                                           (f"b{i}", "t"))):
            rows.append(tuple(1 if c in endpoints else
                              0 if c in markers else None for c in cols))
            labels.append(("edge", i, phase))
    for k in range(r + 1):
        rows.append(tuple([0] * len(core) + [int(j < k) for j in range(r)]))
        labels.append(("background", k))
    return cols, labels, rows


def pi_graph(cols, rows):
    """Construct all actual observed character-state vertices and cooccurrences."""
    graph = {}
    for row in rows:
        observed = [(c, b) for c, b in zip(cols, row) if b is not None]
        for v in observed:
            graph.setdefault(v, set())
        for u, v in combinations(observed, 2):
            graph[u].add(v)
            graph[v].add(u)
    return graph


def separates(graph, removed):
    s, t = ("s", 1), ("t", 1)
    if s in removed or t in removed:
        return False
    seen, todo = {s}, [s]
    while todo:
        u = todo.pop()
        for v in graph[u]:
            if v not in seen and v not in removed:
                if v == t:
                    return False
                seen.add(v)
                todo.append(v)
    return True


def is_minimal(graph, removed):
    return separates(graph, removed) and all(
        not separates(graph, removed - {v}) for v in removed)


def choices(q, r):
    z = {(f"z{j}", 0) for j in range(r)}
    return {frozenset(z | {(f"{'b' if b else 'a'}{i}", 1)
                           for i, b in enumerate(bits)})
            for bits in product((0, 1), repeat=q)}


def all_minimal(graph):
    available = sorted(set(graph) - {("s", 1), ("t", 1)})
    out = set()
    for mask in range(1 << len(available)):
        removed = frozenset(v for k, v in enumerate(available) if mask >> k & 1)
        if is_minimal(graph, removed):
            out.add(removed)
    return out


def tree_check(q, r, cols, labels, rows):
    root, core = ("root",), ("core",)
    parents = {root: root, core: root}
    depths = {root: 0, core: 1}
    for j in range(r):
        v = ("marker", j)
        parents[v] = root if j == 0 else ("marker", j - 1)
        depths[v] = j + 1
    completed = []
    for k, (label, row) in enumerate(zip(labels, rows)):
        v = ("leaf", k)
        if label[0] == "edge":
            parents[v], depths[v] = core, 2
            completed.append(tuple(1 if c[0] != "z" else 0 for c in cols))
        else:
            z = label[1]
            parents[v] = root if z == 0 else ("marker", z - 1)
            depths[v] = z + 1
            completed.append(row)
        assert all(a is None or a == b for a, b in zip(row, completed[-1]))
    for v, p in parents.items():
        if v != root:
            assert depths[p] < depths[v]
    children = {v: set() for v in parents}
    for v, p in parents.items():
        if v != root:
            children[p].add(v)
    assert {v for v, ch in children.items() if not ch} == {
        ("leaf", k) for k in range(len(rows))}

    def state(v, c):
        if v[0] == "leaf":
            return completed[v[1]][cols.index(c)]
        if v == root:
            return 0
        if c[0] != "z":
            return int(v == core)
        return int(v[0] == "marker" and int(c[1:]) <= v[1])

    for c in cols:
        changes = {v for v, p in parents.items() if state(v, c) != state(p, c)}
        expected = {core} if c[0] != "z" else {("marker", int(c[1:]))}
        assert changes == expected


def validate(q, r, exhaustive=False, p=None):
    cols, labels, rows = instance(q, r)
    assert len(cols) == 2*q + 2 + r
    assert len(rows) == 3*q + r + 1
    assert len(set(rows)) == len(rows)
    graph = pi_graph(cols, rows)
    assert set(graph) == {(c, b) for c in cols for b in (0, 1)}
    missing_rows = [row.count(None) for row in rows]
    missing_cols = [sum(row[j] is None for row in rows) for j in range(len(cols))]
    assert sum(missing_rows) == 6*q*q
    assert missing_rows == [2*q] * (3*q) + [0] * (r+1)
    assert max(missing_cols) <= 3*q
    if p is not None:
        assert r == 3*p*q
        assert all((p+1)*u < len(cols) for u in missing_rows)
        assert all((p+1)*u < len(rows) for u in missing_cols)
    family = choices(q, r)
    assert len(family) == 2**q
    for s in family:
        assert len(s) == r+q < len(cols)
        assert len({v[0] for v in s}) == len(s)
        assert is_minimal(graph, s)
    if exhaustive:
        assert all_minimal(graph) == family
    tree_check(q, r, cols, labels, rows)
    return len(family)


def main():
    exhaustive_cases = [(1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2),
                        (3, 0), (3, 1), (3, 2)]
    for q, r in exhaustive_cases:
        validate(q, r, exhaustive=True)
    dense_cases = [(q, p) for q in range(1, 7) for p in range(4)]
    families_checked = 0
    for q, p in dense_cases:
        families_checked += validate(q, 3*p*q, p=p)
    report = {
        "result": "passed",
        "exhaustive_full_vertex_subset_cases": len(exhaustive_cases),
        "largest_exhaustive_q_r": [3, 2],
        "dense_matrix_and_parent_tree_cases": len(dense_cases),
        "dense_family_separators_checked": families_checked,
        "kernel_verification_record": "checks/verification.json",
        "scope": "finite independent checks, not a proof of the parameterized theorem"
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
