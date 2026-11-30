#!/usr/bin/env python3
"""Exact finite checks and package consistency, not a substitute for Lean compilation."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
THETA = F(3, 5)


def matmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b)))
             for j in range(len(b[0]))] for i in range(len(a))]


def reset(pi, alpha):
    return [[(1 - alpha) * pi[j] + alpha * (i == j)
             for j in range(len(pi))] for i in range(len(pi))]


def observation(pi, ell, n, weights):
    words = list(product(range(len(pi)), repeat=n))
    k = reset(pi, THETA ** ell)
    ans = {}
    for y in words:
        ans[y] = sum(weights.get(x, F(0)) *
                     prod(k[xi][yi] for xi, yi in zip(x, y))
                     for x in words)
    assert sum(ans.values()) == 1
    return ans


def prod(xs):
    ans = F(1)
    for x in xs:
        ans *= x
    return ans


def main():
    ratio = 16 ** 16 * THETA ** 90
    assert 0 < ratio < 1
    last = None
    s = 0
    for j in range(4):
        h = 16 ** j
        previous_s = s
        s += h
        budget = F(16 ** s) * THETA ** (6 * h)
        if last is not None:
            assert budget == last * ratio ** (16 ** (j - 1))
        assert budget <= 16 * THETA ** 6 * ratio ** j
        assert 4 * s == 4 * (previous_s + h)
        for t in range(4 * h + 1):
            assert 4 * previous_s + t <= 4 * (previous_s + min(t, h))
        last = budget

    row_checks = 0
    priors = ([F(1, 7), F(6, 7)], [F(1, 3)] * 3, [F(1, 10), F(3, 10), F(3, 5)])
    for pi in priors:
        for alpha in [F(0), F(1, 3), THETA, F(1)]:
            for beta in [F(0), F(2, 7), THETA, F(1)]:
                assert matmul(reset(pi, alpha), reset(pi, beta)) == reset(pi, alpha * beta)
            for i, row in enumerate(reset(pi, alpha)):
                assert all(x >= 0 for x in row) and sum(row) == 1
                chi = sum((p - q) ** 2 / q for p, q in zip(row, pi))
                assert chi == alpha ** 2 * (1 / pi[i] - 1)
                row_checks += 1

    pair_checks = 0
    for pi in priors:
        q = len(pi)
        n = 2
        words = list(product(range(q), repeat=n))
        families = [{x: F(1)} for x in words]
        # Correlated diagonal and off-diagonal head laws.
        families += [{(i, i): F(1, q) for i in range(q)}]
        families += [{(i, (i + 1) % q): F(1, q) for i in range(q)}]
        cost = sum(1 / x for x in pi)
        for ell in [1, 3, 8, 12]:
            laws = [observation(pi, ell, n, w) for w in families]
            for p in laws:
                for qlaw in laws:
                    tv = sum(abs(p[y] - qlaw[y]) for y in words) / 2
                    assert tv ** 2 <= 4 * n * cost * THETA ** (2 * ell)
                    pair_checks += 1

    defs = (LEAN / "BurstPipes/Defs.lean").read_text()
    challenge = (LEAN / "palomar/BurstPipes/Challenge.lean").read_text()
    solution = (LEAN / "palomar/BurstPipes/Solution.lean").read_text()
    markers = ("-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n")
    def block(s):
        return s.split(markers[0], 1)[1].split(markers[1], 1)[0]
    assert block(defs) == block(challenge)

    cfg = json.loads((LEAN / "palomar/BurstPipes/comparator.json").read_text())
    for full_name in cfg["theorem_names"]:
        name = full_name.split(".")[-1]
        pattern = r"theorem " + re.escape(name) + r"\b([\s\S]*?) := by"
        a = re.search(pattern, challenge)
        b = re.search(pattern, solution)
        assert a and b and a.group(1) == b.group(1), name

    holes = []
    for file in sorted(LEAN.rglob("*.lean")):
        if file.name == "Challenge.lean":
            continue
        txt = file.read_text()
        txt = re.sub(r"/-[\s\S]*?-/", "", txt)
        txt = re.sub(r"--[^\n]*", "", txt)
        if re.search(r"\b(sorry|admit|axiom|unsafe)\b", txt):
            holes.append(str(file.relative_to(ROOT)))
    assert not holes, holes
    assert len(re.findall(r"\bsorry\b", challenge)) == len(cfg["theorem_names"])
    print(json.dumps({
        "result": "PASS",
        "ratio_decimal": float(ratio),
        "ratio_exact_less_than_one": True,
        "stage_checks": 4,
        "reset_row_checks": row_checks,
        "pipe_law_pair_checks": pair_checks,
        "palomar_statements_match": len(cfg["theorem_names"]),
        "shared_definitions_match": True,
        "library_or_solution_holes": 0,
        "lean_compiled": False,
        "kernel_axiom_audit_run": False,
        "comparator_run": False
    }, indent=2))


if __name__ == "__main__":
    main()
