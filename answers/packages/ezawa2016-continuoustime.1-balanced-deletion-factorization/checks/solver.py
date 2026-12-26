#!/usr/bin/env python3
"""Exact balance certificate for the finite anchored-deletion family.

Input JSON: {"n": 3, "rates": [[mask, site, "rational"], ...]}.
Every active entry must be supplied. With no filename, runs the epsilon=1/2 demo.
This validates the mathematical generator. It does not estimate rates from data.
"""
from __future__ import annotations
from fractions import Fraction as F
from itertools import permutations
import json
from pathlib import Path
import sys


def sites(mask: int, n: int):
    return [i for i in range(n) if mask & (1 << i)]


def unit_rates(n: int):
    return {(s, i): F(1) for s in range(1 << n) for i in sites(s, n)}


def add_cycle(w, n: int, fixed: int, a: int, b: int, c: int, e: F):
    """Add a six-edge circulation; fixed excludes the three distinguished sites."""
    assert len({a, b, c}) == 3 and not fixed & ((1 << a) | (1 << b) | (1 << c))
    assert 0 <= fixed < (1 << n)
    for x, y in [(a, b), (b, c), (c, a)]:
        s = fixed | (1 << x) | (1 << y)
        w[s, x] += e
        w[s, y] -= e
    return w


def cycle_rates(e=F(1, 2)):
    return add_cycle(unit_rates(3), 3, 0, 0, 1, 2, e)


def incoming_outgoing(n, w, s):
    incoming = sum((w[s | (1 << i), i] for i in range(n) if not s & (1 << i)), F(0))
    outgoing = sum((w[s, i] for i in sites(s, n)), F(0))
    return incoming, outgoing


def certificate(n, w):
    expected = {(s, i) for s in range(1 << n) for i in sites(s, n)}
    if set(w) != expected:
        raise ValueError("Every active rate entry must be present exactly once.")
    if any(x < 0 for x in w.values()):
        raise ValueError("Negative transition rate.")
    violations = []
    for s in range(1 << n):
        entry, exit_ = incoming_outgoing(n, w, s)
        k = s.bit_count()
        if (entry, exit_) != (n - k, k):
            violations.append({"state": s, "incoming": str(entry), "expected_incoming": n-k,
                               "outgoing": str(exit_), "expected_outgoing": k})
    nonlocal_witness = None
    for i in range(n):
        contexts = [(s, w[s, i]) for s in range(1 << n) if s & (1 << i)]
        if contexts:
            first = contexts[0]
            for second in contexts[1:]:
                if first[1] != second[1]:
                    nonlocal_witness = {"site": i, "contexts": [first[0], second[0]],
                                        "rates": [str(first[1]), str(second[1])]}
                    break
        if nonlocal_witness:
            break
    return {"n": n, "states": 1 << n, "active_rates": len(w),
            "balanced": not violations, "violations": violations,
            "nonlocal_witness": nonlocal_witness,
            "scope": "Only the fully occupied specified ancestor.",
            "endpoint_formula_if_balanced": "exp(-|S| t) * (1-exp(-t))^(n-|S|)"}


def forward(n, w, vector):
    """Direct source-state generator accumulation, independent of incoming formula."""
    result = [F(0) for _ in range(1 << n)]
    for s, mass in enumerate(vector):
        for i in sites(s, n):
            moved = mass * w[s, i]
            result[s] -= moved
            result[s ^ (1 << i)] += moved
    return result


def raw_history_weight(n, w, target):
    removed = sites(((1 << n)-1) ^ target, n)
    total = F(0)
    for order in permutations(removed):
        s, weight = (1 << n)-1, F(1)
        for i in order:
            weight *= w[s, i]
            s ^= 1 << i
        assert s == target
        total += weight
    return total


def main():
    if len(sys.argv) == 1:
        n, w = 3, cycle_rates()
    else:
        data = json.loads(Path(sys.argv[1]).read_text())
        n = int(data["n"])
        rows = data["rates"]
        w = {(int(s), int(i)): F(str(v)) for s, i, v in rows}
        if len(w) != len(rows):
            raise ValueError("Duplicate rate entry.")
    print(json.dumps(certificate(n, w), indent=2))


if __name__ == "__main__":
    main()
