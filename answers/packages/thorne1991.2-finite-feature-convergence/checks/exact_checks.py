#!/usr/bin/env python3
"""Independent exact-arithmetic checks, not a substitute for Lean checking.

Histories are enumerated by ancestral blocks. A second implementation builds
features by M/I/D grid paths. Continuous M-steps are NOT implemented: the demo
uses a declared finite rational grid, whose optimizers are computed exactly.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product
import json
from math import comb, prod
from pathlib import Path

Feature = tuple[int, int, int, int, int, int]
ZERO: Feature = (0, 0, 0, 0, 0, 0)
DNA = "ACGT"


@dataclass(frozen=True)
class Block:
    kind: str  # H: surviving ancestral link; E: extinct; N: replacement head
    source: int
    output: tuple[int, ...]


@dataclass(frozen=True)
class History:
    prefix: tuple[int, ...]
    blocks: tuple[Block, ...]


def histories(x: tuple[int, ...], y: tuple[int, ...]):
    """Enumerate link outcomes directly, independently of the grid DP."""
    def rest(i, j):
        if i == len(x):
            if j == len(y):
                yield ()
            return
        for suffix in rest(i + 1, j):
            yield (Block("E", x[i], ()),) + suffix
        for k in range(j + 1, len(y) + 1):
            block_output = y[j:k]
            for suffix in rest(i + 1, k):
                yield (Block("H", x[i], block_output),) + suffix
                yield (Block("N", x[i], block_output),) + suffix
    for p in range(len(y) + 1):
        for blocks in rest(0, p):
            yield History(y[:p], blocks)


def words(h: History):
    return (tuple(b.source for b in h.blocks),
            h.prefix + tuple(c for b in h.blocks for c in b.output))


def counts(h: History):
    c = [0] * 8
    c[7] = len(h.prefix)
    for b in h.blocks:
        if b.kind == "E":
            c[6] += 1
        else:
            c[7] += len(b.output) - 1
            c[5 if b.kind == "N" else b.source if b.source == b.output[0] else 4] += 1
    return tuple(c)


def features_dp(x: tuple[int, ...], y: tuple[int, ...]):
    """Sparse exact reachability; keep the least M/I/D word for each feature.

    The Boolean state says the previous operation was D. An I immediately after
    D begins a replacement block, while all other I operations are tails.
    """
    table = {(0, 0, False): {ZERO: ""}}
    def insert(i, j, d, f, path):
        cell = table.setdefault((i, j, d), {})
        if f not in cell or path < cell[f]:
            cell[f] = path
    def increment(f, k):
        return tuple(v + (i == k) for i, v in enumerate(f))
    for i in range(len(x) + 1):
        for j in range(len(y) + 1):
            for d in (False, True):
                for f, path in list(table.get((i, j, d), {}).items()):
                    if i < len(x):
                        insert(i + 1, j, True, f, path + "D")
                    if j < len(y):
                        insert(i, j + 1, False, increment(f, 5) if d else f, path + "I")
                    if i < len(x) and j < len(y):
                        k = x[i] if x[i] == y[j] else 4
                        insert(i + 1, j + 1, False, increment(f, k), path + "M")
    result = {}
    for d in (False, True):
        for f, path in table.get((len(x), len(y), d), {}).items():
            if f not in result or path < result[f]:
                result[f] = path
    return result


def path_history(x, y, path):
    """Decode a representative path, with D I+ kept as one replacement block."""
    i = j = p = 0
    while p < len(path) and path[p] == "I":
        p += 1
        j += 1
    prefix = y[:j]
    blocks = []
    while p < len(path):
        op = path[p]
        assert op in "DM"
        p += 1
        start = j
        if op == "M":
            j += 1
        while p < len(path) and path[p] == "I":
            p += 1
            j += 1
        kind = "H" if op == "M" else "N" if start != j else "E"
        blocks.append(Block(kind, x[i], y[start:j]))
        i += 1
    assert (i, j) == (len(x), len(y))
    return History(prefix, tuple(blocks))


def factors(a, b, x):
    rho = Q(a, b)
    e = x ** (b - a)
    den = 1 - rho * e
    assert den > 0
    B = rho * (1 - e) / den
    E = (1 - e) / den
    I = 1 - B
    H = x ** b * I
    N = (1 - x ** b - E) * I
    return I, B, E, H, N


def raw(h, a, b, pi, x, z):
    """Literal source likelihood: multiply local ancestral-link factors."""
    I, B, E, H, N = factors(a, b, x)
    def tail(w):
        return prod((pi[c] * B for c in w), start=Q(1))
    value = (1 - Q(a, b)) * Q(a, b) ** len(h.blocks) * I * tail(h.prefix)
    for block in h.blocks:
        s = block.source
        if block.kind == "E":
            value *= pi[s] * E
        else:
            t = block.output[0]
            if block.kind == "H":
                value *= pi[s] * ((z if s == t else 0) + (1 - z) * pi[t]) * H
            else:
                value *= pi[s] * pi[t] * N
            value *= tail(block.output[1:])
    return value


def grouped(xword, yword, f, a, b, pi, x, z):
    """Six-feature formula; no calls to raw, counts, or path_history."""
    I, B, E, H, N = factors(a, b, x)
    w = [H * (1 - z + z / p) for p in pi] + [H * (1 - z), N]
    q = sum(f)
    return ((1 - Q(a, b)) * Q(a, b) ** len(xword) * I *
            prod((pi[c] for c in xword + yword), start=Q(1)) *
            prod((v ** n for v, n in zip(w, f)), start=Q(1)) *
            E ** (len(xword) - q) * B ** (len(yword) - q))


def jc(f):
    return (sum(f[:4]), f[4], f[5])


def fit_grid(fs, xword, yword, a, b, pi, grid):
    scores = {(f, t): grouped(xword, yword, f, a, b, pi, *t) for f in fs for t in grid}
    fit = {f: max(grid, key=lambda t: (scores[f, t], -grid.index(t))) for f in fs}
    return scores, fit


def run_exact_grid(fs, scores, fit, start):
    rank = {f: k for k, f in enumerate(sorted(fs))}
    current = start
    trace = []
    for _ in range(len(fs)):
        t = fit[current]
        nxt = max(fs, key=lambda f: (scores[f, t], -rank[f]))
        trace.append((current, t, nxt))
        if nxt == current:
            assert all(scores[current, u] <= scores[current, t] for u in {u for _, u in scores})
            assert all(scores[f, t] <= scores[current, t] for f in fs)
            return trace
        pf, pg = scores[current, fit[current]], scores[nxt, fit[nxt]]
        assert pf < pg or (pf == pg and rank[nxt] < rank[current])
        current = nxt
    raise AssertionError("finite-feature bound violated")


def check_all():
    binary = [w for n in range(4) for w in product(range(2), repeat=n)]
    cases = list(product(binary, binary))
    cases += [(tuple(map(DNA.index, x)), tuple(map(DNA.index, y))) for x, y in
              [("ACGT", "ACGT"), ("ACGT", "TGCA"), ("AAAA", "TTTT"),
               ("ACAC", "CACA"), ("ATGC", "ATCC"), ("GTT", "GCTG")]]
    pis = [(Q(1, 4),) * 4, (Q(1, 10), Q(2, 10), Q(3, 10), Q(4, 10))]
    pars = [(1, 2, Q(0), Q(0)), (1, 2, Q(1), Q(1)), (1, 2, Q(1), Q(0)),
            (1, 2, Q(1, 3), Q(2, 5)), (2, 3, Q(3, 4), Q(0)), (0, 1, Q(1, 2), Q(1, 2))]
    records = {"sequence_pairs": len(cases), "histories": 0, "factorization_checks": 0,
               "representative_checks": 0, "grid_runs": 0, "certified_steps": 0,
               "max_realized_features": 0, "max_grid_changes": 0}
    grid = list(product([Q(0), Q(1, 4), Q(1, 2), Q(3, 4), Q(1)], repeat=2))
    for xword, yword in cases:
        hs = list(histories(xword, yword))
        assert len(set(hs)) == len(hs)
        fs = features_dp(xword, yword)
        direct = {counts(h)[:6] for h in hs}
        assert set(fs) == direct
        s = min(len(xword), len(yword))
        assert len(fs) <= comb(s + 6, 6)
        assert len({jc(f) for f in fs}) <= comb(s + 3, 3)
        records["histories"] += len(hs)
        records["max_realized_features"] = max(records["max_realized_features"], len(fs))
        for f, path in fs.items():
            h = path_history(xword, yword, path)
            assert words(h) == (xword, yword) and counts(h)[:6] == f
            records["representative_checks"] += 1
        for h in hs:
            assert words(h) == (xword, yword)
            c = counts(h)
            q = sum(c[:6])
            assert q <= s and c[6] == len(xword) - q and c[7] == len(yword) - q
            for pi in pis:
                for a, b, x, z in pars:
                    assert raw(h, a, b, pi, x, z) == grouped(xword, yword, c[:6], a, b, pi, x, z)
                    records["factorization_checks"] += 1
        scores, fit = fit_grid(fs, xword, yword, 1, 2, pis[0], grid)
        global_feature = max(scores.values())
        assert global_feature == max(raw(h, 1, 2, pis[0], *t) for h in hs for t in grid)
        for start in fs:
            trace = run_exact_grid(fs, scores, fit, start)
            records["grid_runs"] += 1
            records["max_grid_changes"] = max(records["max_grid_changes"], len(trace) - 1)
            # Deliberately imperfect first fit, with its exact GLOBAL error.
            t = (Q(1, 2), Q(1, 2))
            eps = scores[start, fit[start]] - scores[start, t]
            nxt = max(fs, key=lambda f: (scores[f, t], tuple(-v for v in f)))
            if scores[start, t] + eps < scores[nxt, t]:
                assert scores[start, fit[start]] < scores[nxt, fit[nxt]]
                records["certified_steps"] += 1
            else:
                assert all(scores[f, t] <= scores[start, t] + eps for f in fs)
    mismatch = History((), (Block("H", 0, (1,)),))
    for x, z in product([Q(1, 5), Q(1, 2), Q(1)], [Q(1, 7), Q(1, 2), Q(1)]):
        v = raw(mismatch, 1, 2, pis[0], x, z)
        assert v == x*x*(1-z)/(64*(2-x)**2)
        assert v < raw(mismatch, 1, 2, pis[0], x, z/2)
    ties = [h for h in histories((0, 0), (0,)) if counts(h)[:6] == (1, 0, 0, 0, 0, 0)]
    assert len(ties) == 2 and ties[0] != ties[1]
    assert all(raw(ties[0], *p[:2], pis[1], *p[2:]) == raw(ties[1], *p[:2], pis[1], *p[2:]) for p in pars)
    records["nonattainment_checks"] = 9
    records["literal_equal_feature_ties"] = len(ties)
    records["status"] = "PASS; exact rational arithmetic; Lean not executed"
    records["parameter_grid"] = "{0,1/4,1/2,3/4,1}^2; finite-grid fits only"
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    result = check_all()
    data = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(data)
    print(data, end="")


if __name__ == "__main__":
    main()
