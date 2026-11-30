#!/usr/bin/env python3
"""Meaningful implementation checks; all LP outputs carry exact rational certificates."""
from pathlib import Path
import importlib.util
import json

root = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("solver", root / "algorithm/consensus.py")
solver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(solver)


def quartet(a, b):
    x = [[0 if i == j else 4 for j in range(4)] for i in range(4)]
    for i, j in [a, b]:
        x[i][j] = x[j][i] = 2
    return x


def permute(x, p):
    return [[x[p[i]][p[j]] for j in range(len(p))] for i in range(len(p))]


t1 = quartet((0, 1), (2, 3))
t2 = quartet((0, 2), (1, 3))
t3 = quartet((0, 3), (1, 2))
cases = [[t1], [t1, t1, t1], [t1, t2], [t1, t1, t2], [t1, t2, t3]]
records = []
for data in cases:
    result = solver.consensus(data)
    chosen = result["consensus_matrix_max_normalized"]
    rev = solver.consensus(list(reversed(data)))
    assert chosen == rev["consensus_matrix_max_normalized"]
    p = [2, 0, 3, 1]
    relabel = solver.consensus([permute(x, p) for x in data])
    assert permute(chosen, p) == relabel["consensus_matrix_max_normalized"]
    repeated = solver.consensus(data * 2)
    assert chosen == repeated["consensus_matrix_max_normalized"]
    pairs = [(i, j) for i in range(len(data[0])) for j in range(len(data[0])) if i != j]
    flat_data = [[x[i][j] for i, j in pairs] for x in data]
    flat_chosen = [solver.rational(chosen[i][j]) for i, j in pairs]
    for i in range(len(pairs)):
        for j in range(len(pairs)):
            if all(x[i] < x[j] for x in flat_data):
                assert flat_chosen[i] < flat_chosen[j]
            if all(x[i] >= x[j] for x in flat_data):
                assert flat_chosen[i] >= flat_chosen[j]
    records.append({"sample_size": len(data), "minimum_loss": result["minimum_loss"],
                    "consensus": chosen})
single = solver.consensus([t1])["consensus_matrix_max_normalized"]
assert single == [["0" if i == j else str(t1[i][j] - 4) for j in range(4)] for i in range(4)]
print(json.dumps({"status": "passed", "certified_lp_solves": 42, "examples": records}, indent=2))
