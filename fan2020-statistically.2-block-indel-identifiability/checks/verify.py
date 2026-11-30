#!/usr/bin/env python3
"""Exact finite certificates and static synchronization checks; no Lean invocation.

The numerical part implements the credited adaptive-uniformization construction,
not the new theorem's proof. All probabilities and error bars use fractions.
"""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LAM, MU, DELTA, NU = F(1, 4), F(1, 2), F(1, 8), F(1, 3)
C = LAM + MU + DELTA + NU
B = 2


def strings(n):
    return ["".join(x) for k in range(n + 1) for x in product("01", repeat=k)]


def events(x):
    out = []
    for i in range(len(x) + 1):
        out.append((x[:i] + "01" + x[i:], LAM))
    for i in range(len(x)):
        out.append((x[:i] + x[i + 1 :], MU))
    for i in range(max(0, len(x) - 2)):
        out.append((x[:i] + x[i + 3 :], DELTA))
    for i, letter in enumerate(x):
        if letter == "0":
            out.append((x[:i] + "1" + x[i + 1 :], NU))
    return out


def rate(x):
    return sum((r for _, r in events(x)), F(0))


def row(x):
    return [(x, -rate(x))] + events(x)


def aggregate(packet):
    out = defaultdict(F)
    for x, w in packet:
        out[x] += w
    return {x: w for x, w in out.items() if w}


def packet_step(packet):
    return [(z, w * r) for x, w in packet for z, r in row(x)]


def dictionary_step(state):
    """Independent, combined implementation of right multiplication by Q."""
    out = defaultdict(F)
    for x, mass in state.items():
        out[x] -= mass * rate(x)
        for z, r in events(x):
            out[z] += mass * r
    return {x: w for x, w in out.items() if w}


def variation(packet):
    return sum((abs(w) for _, w in packet), F(0))


def generator_checks():
    states = strings(8)
    for x in states:
        ev = events(x)
        n = len(x)
        expected = LAM * (n + 1) + MU * n + DELTA * max(0, n - 2) + NU * x.count("0")
        assert rate(x) == expected <= C * (1 + n)
        assert all(r >= 0 and len(z) <= n + B for z, r in ev)
        assert sum((r for _, r in row(x)), F(0)) == 0
        assert variation(row(x)) == 2 * rate(x)
    assert aggregate(row("")).get("01", 0) == LAM
    assert aggregate(row("01")).get("", 0) == 0
    assert ("01", LAM) in events("")
    assert ("", DELTA) in events("010")
    return {"states_checked": len(states), "max_length": 8,
            "C": str(C), "B": B, "unidirectional_edge": ["", "01"],
            "block_event_sizes": [2, -3]}


def expansion_checks():
    cases = 0
    max_entries = 0
    for x in strings(2):
        # A genuinely signed packet with repeated states exercises cancellation.
        v = [(x, F(2, 3)), ("", -F(5, 4)), (x, -F(1, 6))]
        M = max(len(y) for y, _ in v)
        A = variation(v)
        D = 2 * C * (M + B + 1)
        current, combined = v, aggregate(v)
        product_bound = F(1)
        for k in range(4):
            assert aggregate(current) == combined
            assert all(len(y) <= M + k * B for y, _ in current)
            assert variation(current) <= A * product_bound <= A * D**k * factorial(k)
            if k:
                assert sum(combined.values(), F(0)) == 0
            cases += 1
            max_entries = max(max_entries, len(current))
            if k < 3:
                product_bound *= 2 * C * (1 + M + k * B)
                current = packet_step(current)
                combined = dictionary_step(combined)
    return {"signed_expansions_checked": cases, "maximum_order": 3,
            "largest_uncombined_packet": max_entries}


def adaptive(root, M, z, cutoff):
    """Lower probabilities and a rigorous common coordinate tail at time -log(z)/c.

    A proposal clock has rates c(m+k), c=C*max(1,B), m=M+1. Its
    negative-binomial count law is mixed with the finite embedded kernels.
    """
    assert len(root) <= M and 0 < z < 1
    b, m = max(1, B), M + 1
    c = C * b
    state = {root: F(1)}
    lower = defaultdict(F)
    weight_sum = F(0)
    largest_support = 0
    weights = []
    for k in range(cutoff + 1):
        weight = F(comb(m + k - 1, k)) * z**m * (1 - z)**k
        if k:
            assert weight == weights[-1] * F(m + k - 1, k) * (1 - z)
        weights.append(weight)
        weight_sum += weight
        assert 0 <= weight_sum <= 1
        assert sum(state.values(), F(0)) == 1
        assert all(p >= 0 and len(x) <= M + k * B for x, p in state.items())
        for x, p in state.items():
            lower[x] += weight * p
        largest_support = max(largest_support, len(state))
        if k == cutoff:
            break
        proposal_rate = c * (m + k)
        next_state = defaultdict(F)
        for x, p in state.items():
            assert rate(x) <= proposal_rate
            next_state[x] += p * (1 - rate(x) / proposal_rate)
            for y, r in events(x):
                next_state[y] += p * r / proposal_rate
        state = {x: p for x, p in next_state.items() if p}
    assert sum(lower.values(), F(0)) == weight_sum
    return dict(lower), 1 - weight_sum, largest_support


def separator(a, b, lower_a, lower_b, tail):
    best = None
    for y in sorted(set(lower_a) | set(lower_b)):
        pa, pb = lower_a.get(y, F(0)), lower_b.get(y, F(0))
        gap = abs(pa - pb) - tail
        if gap > 0 and (best is None or gap > best[0]):
            best = (gap, y, pa, pb)
    assert best is not None, (a, b)
    gap, y, pa, pb = best
    return {"roots": [a, b], "observation": y,
            "first_interval": [str(pa), str(pa + tail)],
            "second_interval": [str(pb), str(pb + tail)],
            "certified_gap": str(gap)}


def separation_checks():
    roots, M, z, cutoff = strings(2), 2, F(3, 4), 4
    approximations = {x: adaptive(x, M, z, cutoff) for x in roots}
    tails = {v[1] for v in approximations.values()}
    assert len(tails) == 1
    tail = tails.pop()
    certificates = [separator(a, b, approximations[a][0], approximations[b][0], tail)
                    for a, b in combinations(roots, 2)]
    minimum_gap = min(F(x["certified_gap"]) for x in certificates)
    assert minimum_gap > 0
    # Mixture coefficients are applied to probability lower bounds; their sum is one.
    mixtures = [{"00": F(3, 10), "1": F(7, 10)},
                {"01": F(2, 5), "0": F(3, 5)}]
    mixed = []
    for mixture in mixtures:
        assert sum(mixture.values(), F(0)) == 1
        out = defaultdict(F)
        for x, weight in mixture.items():
            for y, p in approximations[x][0].items():
                out[y] += weight * p
        mixed.append(out)
    mixture_certificate = separator("mixture_0", "mixture_1", *mixed, tail)
    return {"method": "adaptive uniformization (van Moorsel–Sanders 1994)",
            "z": str(z), "time": "-log(3/4)/(29/12)", "cutoff": cutoff,
            "tail": str(tail), "minimum_certified_gap": str(minimum_gap),
            "largest_embedded_support": max(v[2] for v in approximations.values()),
            "root_count": len(roots), "pair_count": len(certificates),
            "certificates": certificates, "mixture_certificate": mixture_certificate}


def shared(text):
    begin = "-- BEGIN SHARED DEFINITIONS\n"
    end = "-- END SHARED DEFINITIONS\n"
    assert text.count(begin) == text.count(end) == 1
    return text[text.index(begin):text.index(end) + len(end)]


def declarations(text):
    return dict(re.findall(r"(?m)^theorem (\w+)([\s\S]*?) := by", text))


def static_checks():
    lean = ROOT / "lean"
    challenge = (lean / "palomar/BlockIndel/Challenge.lean").read_text()
    solution = (lean / "palomar/BlockIndel/Solution.lean").read_text()
    defs = (lean / "BlockIndel/Defs.lean").read_text()
    assert shared(defs) == shared(challenge)
    assert re.findall(r"(?m)^import (\S+)", challenge) == ["Mathlib"]
    chal, sol = declarations(challenge), declarations(solution)
    assert chal == sol and len(chal) == 17
    all_library = "\n".join(p.read_text() for p in (lean / "BlockIndel").glob("*.lean"))
    lib = declarations(all_library)
    for name, signature in chal.items():
        assert signature == lib[name], name
    for path in [*(lean / "BlockIndel").glob("*.lean"), lean / "palomar/BlockIndel/Solution.lean"]:
        text = re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), path
    assert len(re.findall(r"\bsorry\b", challenge)) == len(chal)
    manifest = json.loads((lean / "lake-manifest.json").read_text())
    assert manifest["name"] == "BlockIndel"
    assert manifest["packages"][0]["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    return {"targets": list(chal), "target_count": len(chal),
            "shared_definition_sha256": hashlib.sha256(shared(defs).encode()).hexdigest(),
            "proof_admissions": 0, "independent_challenge_placeholders": len(chal),
            "lean_compiled": False, "kernel_checked": False,
            "comparator_run": False, "nanoda_run": False}


def main():
    results = {"status": "finite rational and static checks passed",
               "generator": generator_checks(), "expansions": expansion_checks(),
               "separation": separation_checks(), "static": static_checks()}
    (ROOT / "checks/results.json").write_text(json.dumps(results, indent=2) + "\n")
    print(results["status"])
    print(json.dumps({"generator_states": results["generator"]["states_checked"],
                      "signed_expansions": results["expansions"]["signed_expansions_checked"],
                      "root_pairs_separated": results["separation"]["pair_count"],
                      "tail": results["separation"]["tail"],
                      "minimum_gap": results["separation"]["minimum_certified_gap"],
                      "matching_targets": results["static"]["target_count"],
                      "Lean": "not compiled"}, indent=2))


if __name__ == "__main__":
    main()
