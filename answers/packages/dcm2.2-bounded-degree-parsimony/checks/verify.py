#!/usr/bin/env python3
"""Check the signed graph construction and optimizers by literal binary tree scoring."""

import argparse
from itertools import product, combinations
import json
from pathlib import Path
from random import Random
import subprocess

from cuts import encode, observations, sign_edges
from radius_solver import character_score, literal_tree, sankoff
from resolve import approximate, cover


def cut(n, pairs):
    return max(sum(x[u] != x[v] for u, v in pairs) for x in product(range(2), repeat=n))


def check_signs(n, signed):
    assert len(signed) == 2*n
    for v, sign in product(range(n), range(2)):
        assert sum(sign == s and v in (u, w) for u, w, s in signed) == 2
    rows = observations(n, signed)
    assert len(set(rows)) == len(rows)
    bg = "0" + "0101"*n + "1"
    for row in rows:
        assert len(row) == len(bg) and row.count("1") == 2*n + 1
        assert sum(x != y for x, y in zip(row, bg)) == 4
    assert len(set(zip(*rows))) == len(bg)
    assert errors(n, rows) == [0] + [2]*(4*n) + [0]
    return rows


def errors(n, rows):
    bg = "0" + "0101"*n + "1"
    return [sum(row[i] != b for row in rows) for i, b in enumerate(bg)]


def graph_tests():
    for n, pairs in [(4, list(combinations(range(4), 2))),
                     (6, list(product(range(3), range(3, 6)))),
                     (8, [(v, w) for v, w in combinations(range(8), 2)
                          if (v ^ w).bit_count() == 1])]:
        maximum = cut(n, pairs)
        result = encode(n, pairs, maximum)
        signed = result["signed_edges"]
        assert check_signs(2*n, signed) == result["characters"]
        target = 2*maximum + n
        assert cut(2*n, [(u, v) for u, v, _ in signed]) == target
        best = result["baseline"] + (4*n-target)//2
        for k in range(len(pairs)+1):
            assert (best <= encode(n, pairs, k)["budget"]) == (k <= maximum)
        if n == 4:
            assert cover(2*n, result["characters"], list(range(2*n)))[1] == best
    for bad in [[(0, 1)]*6, [(0, 0)], [(4, 1)], [(0, False)], []]:
        expect_failure(encode, 4, bad, 0)
    pairs = list(combinations(range(5), 2))
    signed = sign_edges(5, pairs)
    rows = check_signs(5, signed)
    bits = [tuple(map(int, row)) for row in rows]
    for modes in product(range(3), repeat=5):
        nodes = literal_tree(modes)
        value = sum(sankoff(nodes, row) for row in bits)
        failed = sum(all(modes[x] != 1-s for x in (u, v)) for u, v, s in signed)
        assert value == 80 + failed
        completed = [m == 0 for m in modes]
        crossing = sum(completed[u] != completed[v] for u, v in pairs)
        assert 2 * failed + crossing >= 10
        if 2 not in modes:
            assert 2 * failed + crossing == 10
    for n in [5, 6, 7, 11]:
        pairs = [(i, (i+j) % n) for i in range(n) for j in (1, 2)]
        # Distinct components exercise the sign rule at a circuit boundary.
        check_signs(n*2, sign_edges(n*2, pairs + [(n+v, n+w) for v, w in pairs]))
    return rows, signed


def expect_failure(f, *args):
    try:
        f(*args)
    except ValueError:
        return
    raise AssertionError(args)


def compare(queries, expected, n, rows, pins, q, signed=()):
    optimum, approximation = cover(n, rows, pins), approximate(n, rows, q)
    bits = [tuple(map(int, row)) for row in rows]
    bg = "0" + "0101"*n + "1"
    d = sum(sum(x != y for x, y in zip(row, bg)) for row in rows)
    values = []
    for modes in product(range(3), repeat=n):
        nodes = literal_tree(modes)
        score = sum(sankoff(nodes, site) for site in bits)
        assert abs(score-(2*n+1)*len(rows)) <= d
        assert sum(character_score(site, modes) for site in bits) == score
        values.append(score)
    assert optimum[1] == min(values)
    assert q*approximation[1] <= (q+1)*min(values)
    for modes, value in (optimum, approximation):
        nodes = literal_tree(modes)
        assert value == sum(sankoff(nodes, site, True)["score"] for site in bits)
    queries.append(dict(n=n, bits=[list(map(bool, row)) for row in bits], fixed=pins, q=q,
                        edges=[[v, [w, bool(s)]] for v, w, s in signed]))
    observed = observations(n, signed)
    expected.append([list(optimum), list(approximation), [list(map(int, row)) for row in observed],
                     len(signed)*(2*n-2), errors(n, observed), d])


def tests(run_lean):
    queries, expected = [], []
    rows, signed = graph_tests()
    compare(queries, expected, 5, rows, [0, 1, 2, 3], 1, signed)
    rng = Random(9322)
    for n in range(5):
        bg = "0" + "0101"*n + "1"
        for d in range(3):
            row = list(bg)
            for p in rng.sample(range(len(bg)), d):
                row[p] = "0" if row[p] == "1" else "1"
            compare(queries, expected, n, ["".join(row), bg], [], 1)
        for _ in range(14):
            rows = ["".join(rng.choices("01", k=len(bg))) for _ in range(rng.randrange(7))]
            active = [[v for v in range(n) if row[4*v+1] == row[4*v+2]
                       and row[4*v+3] == row[4*v+4]] for row in rows]
            pins = sorted(set(v for a in active for v in a[1:]))
            rng.shuffle(pins)
            compare(queries, expected, n, rows, pins, rng.randint(1, 6))
    for pins in [[], [2], [False], [0, 0]]:
        expect_failure(cover, 2, ["0001100111"], pins)
    expect_failure(approximate, 0, [], 0)
    expect_failure(cover, 0, ["011"], [])
    expect_failure(cover, 1, ["x01011"], [])
    print("PASS signed graph thresholds, labels, exact cover optima and score bounds")
    if run_lean:
        cmd = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "scripts/RunProfile.lean"]
        raw = subprocess.check_output(cmd, input=json.dumps(queries), text=True,
                                      cwd=Path(__file__).resolve().parents[1]/"lean")
        actual = json.loads(raw)
        for result, want, query in zip(actual, expected, queries, strict=True):
            assert result == want, (result, want, query)
        print("PASS Lean and Python agreement on matrices, errors, scores and selected refinements")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", action="store_true")
    tests(parser.parse_args().lean)
