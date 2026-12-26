#!/usr/bin/env python3
"""Independent checks for the finite-sequence ASTRAL research draft.

Standard library only. These checks do not compile Lean and do not certify the
continuous probability argument. All pseudo-random checks use a fixed seed.
"""
from __future__ import annotations

import itertools
import json
import math
from pathlib import Path
import random
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def species_schedule(n: int, rng: random.Random):
    """A binary species hierarchy; population merges happen at increasing times."""
    active = list(range(n))
    times = sorted(rng.uniform(0.001, 1.99) for _ in range(n - 1))
    schedule = []
    for k, t in enumerate(times):
        a, b = rng.sample(active, 2)
        active.remove(a)
        active.remove(b)
        parent = n + k
        active.append(parent)
        schedule.append((t, a, b, parent))
    return schedule


def genealogy(n: int, rng: random.Random):
    """MSC with one integrated-hazard exponential threshold per global event.

    Independent Exp(C(m,2)) proxy clocks are sampled once. Population boundaries
    consume hazard, never restart or redraw that clock.
    """
    schedule = species_schedule(n, rng)
    H = schedule[-1][0]
    populations = {i: [i] for i in range(n)}
    node_time = {i: 0.0 for i in range(n)}
    children = {}
    cursor = 0
    time = 0.0
    clocks = []
    intervals = []
    m = n
    while m > 1:
        threshold = rng.expovariate(1.0)
        clock = threshold / math.comb(m, 2)
        clocks.append(clock)
        previous = time
        unused = threshold
        while True:
            eligible = [
                (pop, a, b)
                for pop, lineages in populations.items()
                for a, b in itertools.combinations(lineages, 2)
            ]
            hazard = len(eligible)
            boundary = schedule[cursor][0] if cursor < len(schedule) else math.inf
            if hazard and unused / hazard < boundary - time:
                time += unused / hazard
                pop, a, b = rng.choice(eligible)
                parent = n + len(children)
                children[parent] = (a, b)
                node_time[parent] = time
                populations[pop].remove(a)
                populations[pop].remove(b)
                populations[pop].append(parent)
                break
            assert math.isfinite(boundary)
            unused -= hazard * (boundary - time)
            assert unused >= -1e-12
            time = boundary
            _, a, b, parent = schedule[cursor]
            populations[parent] = populations.pop(a) + populations.pop(b)
            cursor += 1
        intervals.append(time - previous)
        assert time - previous + 1e-10 >= clock
        assert time <= max(previous, H) + clock + 1e-10
        m -= 1
    root = max(children)
    a, b = children[root]
    edge_lengths = [
        node_time[u] - node_time[v]
        for u, vs in children.items()
        if u != root
        for v in vs
    ]
    edge_lengths.append(2 * node_time[root] - node_time[a] - node_time[b])
    assert min(edge_lengths) + 1e-10 >= min(clocks)
    assert node_time[root] <= H + sum(clocks) + 1e-10
    return H, node_time[root], min(edge_lengths), clocks


def clipped_cdf(rate: float, s: float, y: float) -> float:
    """CDF of min(E,1) exp(-sE), by bisection on its monotone pieces."""
    def weight(t):
        return min(t, 1.0) * math.exp(-s * t)

    turning = min(1.0, 1.0 / s)
    peak = weight(turning)
    if y >= peak:
        return 1.0
    lo, hi = 0.0, turning
    for _ in range(100):
        mid = (lo + hi) / 2
        if weight(mid) <= y:
            lo = mid
        else:
            hi = mid
    small = -math.expm1(-rate * ((lo + hi) / 2))
    middle = 0.0
    if turning < 1.0 and y > weight(1.0):
        lo, hi = turning, 1.0
        for _ in range(100):
            mid = (lo + hi) / 2
            if weight(mid) > y:
                lo = mid
            else:
                hi = mid
        lower = (lo + hi) / 2
        middle = math.exp(-rate * lower) - math.exp(-rate)
    large = math.exp(-rate * max(1.0, -math.log(y) / s))
    return small + middle + large


def check_clocks():
    rng = random.Random(20261129)
    count = 0
    for n in (4, 5, 8, 16, 32):
        for _ in range(100):
            H, height, edge, clocks = genealogy(n, rng)
            for s in (0.2, 0.8, 1.5):
                proxy = math.exp(-s * (H + sum(clocks))) * min(1.0, *clocks)
                actual = math.exp(-s * height) * min(edge, 1.0)
                assert proxy <= actual + 1e-12
            count += 1
    return count


def check_scalar():
    count = 0
    for rate in (1.0, 3.0, 6.0, 10.0):
        for s in (0.1, 0.4, 0.9, 1.0, 2.0, 4.0):
            alpha = min(1.0, 0.9 * rate / s)
            for j in range(-80, 21):
                y = 10 ** (j / 10)
                lhs = clipped_cdf(rate, s, y)
                rhs = (rate * math.exp(s) + 1) * y ** alpha
                assert 0 <= lhs <= 1 + 1e-12
                assert lhs <= rhs + 1e-12
                count += 1
    for N in range(150):
        lhs = sum((j + 1) * (3 / 8) ** j for j in range(N))
        rhs = 1 - (N + 1) * (3 / 8) ** N + N * (3 / 8) ** (N + 1)
        assert math.isclose((25 / 64) * lhs, rhs, abs_tol=2e-14)
        assert lhs <= 64 / 25 + 1e-14
    return count


def check_margins():
    # Homogeneous inequality: integer masses suffice; divide by total for probabilities.
    count = 0
    for entries in itertools.product(range(3), repeat=9):
        if not any(entries):
            continue
        M = [entries[3 * i: 3 * i + 3] for i in range(3)]
        true = [sum(row) for row in M]
        estimated = [sum(M[i][j] for i in range(3)) for j in range(3)]
        error = sum(M[i][j] for i in range(3) for j in range(3) if i != j)
        for i, j in itertools.permutations(range(3), 2):
            assert true[i] - true[j] - 2 * error <= estimated[i] - estimated[j]
            count += 1
    for p0 in range(1, 12):
        for p1 in range(8):
            for eta in range(p0 + 1):
                assert (p0 - eta) - (p1 + eta) == (p0 - p1) - 2 * eta
    return count


def check_budgets():
    count = 0
    for n, s, H, f in itertools.product((4, 8, 20), (0.2, 0.8, 2.0), (0.5, 2.0), (0.5, 0.1, 0.01)):
        alpha = min(1.0, 0.8 / s)
        a = alpha * s
        rates = [math.comb(j, 2) for j in range(2, n + 1)]
        A = math.exp(a * H) * sum(
            (rate * math.exp(s) + 1) * math.prod(
                other / (other - a) for k, other in enumerate(rates) if k != i
            ) for i, rate in enumerate(rates)
        )
        A_upper = 3 * math.exp(a * H) / (1 - a) * (math.exp(s) * math.comb(n + 1, 3) + n - 1)
        assert A <= A_upper * (1 + 1e-12)
        b = 0.01
        K = 3 * n * (n - 1) * A * (32 / b ** 2) ** (alpha / 2)
        gap = -math.expm1(-f)
        for rho in (1, 4):
            for rate in (s, 1.0, 1.001, 0.999):
                k = rho * (n - 1)
                h = 2 * (n - 1) * k * math.exp(rate * (H + 1))
                C = 4 if rate == 1 else 4 + 3 * rate / abs(1 - rate)
                t = gap / (12 * math.e * C)
                z0 = (t / (4 * math.log(math.e / t)) if rate == 1
                      else t ** max(rate, 1))

                def F(z):
                    if rate == 1:
                        return z * (1 + max(0, -math.log(z)))
                    return z ** (1 / max(rate, 1))

                for z in (z0, 0.01, 0.999, 1):
                    v = -math.log(z) / rate
                    integral = v if rate == 1 else math.expm1((rate - 1) * v) / (rate - 1)
                    assert 3 * math.exp(-v) + z * (1 + 3 * rate * integral) <= C * F(z) * (1 + 1e-12)
                for D, c in ((n * (n - 1), 32), (101 * n * (n - 1), 128)):
                    sites = math.ceil(c * h ** 2 * math.log(D) / (b * z0) ** 2)
                    arg = h * math.sqrt(c * math.log(D) / sites) / b
                    assert 3 * math.e * C * F(arg) <= (gap / 4) * (1 + 1e-12)
                    for y in (0, 1, math.log(D), 2 * math.log(D), 200):
                        assert min(1, D * math.exp(-y)) <= math.exp(1 - y / math.log(D)) * (1 + 1e-12)
        logL = (2 / alpha) * math.log(4 * K / gap)
        eta = K * math.exp(-(alpha / 2) * logL)
        assert eta <= gap / 4 * (1 + 1e-12)
        m = math.ceil(8 / gap ** 2 * math.log(2 * math.comb(n, 4) / 0.05))
        failure = 2 * math.comb(n, 4) * math.exp(-m * gap ** 2 / 8)
        assert failure <= 0.05 * (1 + 1e-12)
        count += 1
    return count


def strip_comments(text: str) -> str:
    # Sources contain no nested block comments; this is a static hole scan, not a Lean parser.
    without_strings = re.sub(r'"(?:\\.|[^"\\])*"', '""', text)
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", without_strings, flags=re.S))


def signatures(text: str):
    return {
        m.group(1): " ".join(m.group(0).split()[:-2])
        for m in re.finditer(r"(?ms)^theorem\s+(\w+)\b.*?:=\s*by", text)
    }


def check_package():
    lean = ROOT / "lean"
    subprocess.run(["python3", str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True,
                   capture_output=True, text=True)
    challenge = lean / "palomar/EstimatedGenes/Challenge.lean"
    solution = lean / "palomar/EstimatedGenes/Solution.lean"
    c, s = signatures(challenge.read_text()), signatures(solution.read_text())
    assert c == s, "Challenge/Solution declaration signatures differ"
    comparator = json.loads((challenge.parent / "comparator.json").read_text())
    assert set(comparator["theorem_names"]) == {"EstimatedGenesChallenge." + k for k in c}
    for path in sorted(lean.rglob("*.lean")):
        if path == challenge:
            continue
        source = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", source), path
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge.read_text()))) == len(c)
    return len(c)


def main():
    report = {
        "integrated_hazard_genealogies": check_clocks(),
        "scalar_exponential_cases": check_scalar(),
        "exact_integer_margin_comparisons": check_margins(),
        "explicit_budget_cases": check_budgets(),
        "matched_palomar_theorems": check_package(),
        "scope": "numerical checks and source alignment",
        "status": "PASS: independent diagnostics and source-package checks",
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
