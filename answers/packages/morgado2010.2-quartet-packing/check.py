"""Check hard-model projections, local conflicts and the trial witnesses."""
import itertools as it
import json
from pathlib import Path
import subprocess
import sys
from statistics import median

import z3

from bench import cases
from mqc import METHODS, anchor, cores, packing, rank, reports, topologies
from sample import hierarchy, sample, table


def trees(xs):
    if len(xs) == 1:
        yield xs[0]
    else:
        for mask in range(1, 1 << (len(xs)-1)):
            a = tuple(x for i, x in enumerate(xs) if mask >> i & 1)
            b = tuple(x for x in xs if x not in a)
            yield from it.product(trees(a), trees(b))


def projections(n, encoder):
    """Project onto all resolutions at once and block each complete table."""
    lines = []
    q = [t for s in it.combinations(range(n), 4) for t in topologies(s)]
    encoder(n, q, lines.append)
    solver = z3.Solver()
    solver.from_string("\n".join(lines))
    bits = [(z3.Int(f"q{i}") == 1 if encoder == rank else z3.Bool(f"q{i}"))
            for i in range(len(q))]
    out = set()
    while (status := solver.check()) == z3.sat:
        model = solver.model()
        hits = [z3.is_true(model.eval(b)) for b in bits]
        digits = ""
        for i in range(0, len(bits), 3):
            group = hits[i:i+3]
            assert sum(group) == 1
            digits += str(group.index(True))
        assert digits not in out
        out.add(digits)
        solver.add(z3.Or([bit != value for bit, value in zip(bits, hits)]))
    assert status == z3.unsat
    return out


def distance(a, b):
    return sum(x != y for x, y in zip(a, b, strict=True))


def small():
    for n in range(4, 8):
        feasible = {table(n, hierarchy((0, t))) for t in trees(tuple(range(1, n)))}
        if n <= 6:
            assert feasible == projections(n, anchor) == projections(n, rank)
        inputs = (map("".join, it.product("012", repeat=5)) if n == 5
                  else [sample(n, p, n) for p in (0, 25, 50, 100)])
        for data in inputs:
            conflicts = cores(reports(n, data), n)
            blocks = list(packing(conflicts))
            used = {i for block in blocks for i in block}
            assert len(used) == 3 * len(blocks)
            for tree in feasible:
                hit = [x == y for x, y in zip(tree, data, strict=True)]
                assert all(not all(hit[i] for i in c) for c in conflicts)
                v = sum(not h for i, h in enumerate(hit) if i not in used)
                for block in blocks:
                    count = sum(hit[i] for i in block)
                    v += int(count < 1) + int(count < 2)
                assert v + len(blocks) == distance(tree, data)
            yield n, data, min(distance(t, data) for t in feasible)


def confirm(n, data, blocks):
    """Reject a purported packing if any block fits a five-leaf tree."""
    local = {table(5, hierarchy((0, t))) for t in trees((1, 2, 3, 4))}
    scopes = list(it.combinations(range(n), 4))
    assert len({i for block in blocks for i in block}) == 3 * len(blocks)
    for block in blocks:
        labels = sorted({x for i in block for x in scopes[i]})
        assert len(labels) == 5 and len(block) == 3
        local_index = {s: i for i, s in enumerate(it.combinations(labels, 4))}
        for t in local:
            assert any(t[local_index[scopes[i]]] != data[i] for i in block)


def witness(n, row):
    values = row["witness"]
    rank_mode = row["method"].startswith("rank")
    leaves = range(0 if rank_mode else 1, n)
    sides = {frozenset([i]) for i in leaves}
    pairs = list(it.combinations(leaves, 2))
    if rank_mode:
        assert all(1 <= v <= (n+1)//2 for v in values)
        m = dict(zip(pairs, values, strict=True))
        m.update({(j,i): m[i,j] for i,j in pairs})
        for i, j, k in it.combinations(leaves, 3):
            x, y, z = sorted((m[i,j], m[i,k], m[j,k]))
            assert x < y == z
        sides.update(frozenset(k for k in leaves if k == i or m[i,k] <= m[i,j])
                     for i,j in pairs)
    else:
        assert all(v in (0, 1, 2) for v in values)
        outside = {p: set() for p in pairs}
        for (i,j,k), v in zip(it.combinations(leaves, 3), values, strict=True):
            a,b,c = ((i,j,k), (i,k,j), (j,k,i))[v]
            outside[a,b].add(c)
        sides.update(frozenset(leaves) - exc for exc in outside.values())
    assert len(sides) == 2*len(leaves)-1 and frozenset(leaves) in sides
    assert all(a <= b or b <= a or not a & b for a,b in it.combinations(sides, 2))
    digits = table(n, sides)
    if not rank_mode:
        for i, (a,b,c,d) in enumerate(it.combinations(range(n), 4)):
            if a:
                break
            assert values[i] == 2 - int(digits[i])
    return digits


def verify(path, binary=None):
    instances = list(small())
    rows = [json.loads(line) for line in Path(path).read_text().splitlines()]
    keys = {(r["n"], r["seed"], r["rate"], r["method"]) for r in rows}
    assert len(keys) == len(rows)
    assert keys == {(*key, method) for key in cases() for method in METHODS}
    for n, seed, p in cases():
        data = sample(n, p, seed)
        subset = [r for r in rows if (r["n"], r["seed"], r["rate"]) == (n, seed, p)]
        blocks = list(packing(cores(reports(n, data), n)))
        confirm(n, data, blocks)
        offset = len(blocks)
        losses = set()
        for row in subset:
            assert row["offset"] == (offset if row["method"].endswith("pack") else 0)
            assert 0 <= row["build"] <= row["seconds"]
            if row["status"] == "optimal":
                assert row["seconds"] <= 5
                loss = distance(witness(n, row), data)
                assert loss == row["loss"] and loss >= offset
                losses.add(loss)
            else:
                assert row["status"] == "timeout" and "loss" not in row
        assert len(losses) == 1
        instances.append((n, data, losses.pop()))
    if binary:
        case_data = "".join(f"{n} {d}\n" for n,d,_ in instances)
        result = subprocess.check_output([binary], input=case_data, text=True)
        assert list(map(int, result.split())) == [v for _,_,v in instances]
    for n in (10,15):
        for method in METHODS:
            group = [r for r in rows if r["n"] == n and r["method"] == method]
            done = [r for r in group if r["status"] == "optimal"]
            capped = [r["seconds"] if r in done else 5.0 for r in group]
            print(n, method, len(done), round(median(capped), 4),
                  sum(r["loss"] == r["offset"] for r in done))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify(*sys.argv[1:])
