#!/usr/bin/env python3
"""Exact arithmetic checks and source alignment, never a Lean verification claim."""
from fractions import Fraction as Q
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def point(u, r, j):
    return Q(u), Q(r), j


def dist2(p, q):
    u, r, i = p
    v, t, j = q
    return (u - v) ** 2 + (r - t if i == j else r + t) ** 2


def geo(p, q, s):
    u, r, i = p
    v, t, j = q
    h = (1 - s) * u + s * v
    if i == j:
        return point(h, (1 - s) * r + s * t, i)
    radial = (1 - s) * r - s * t
    return point(h, radial, i) if radial >= 0 else point(h, -radial, j)


def vertices(R):
    return [point(0, 1, 0), point(R, R * R, 1), point(R, R * R, 2)]


def stem(R, q):
    return point(R * q, 1 - (R * R + 1) * q, 0)


def f(R, q):
    return R * R + 1 + 2 * q + (R * R + (R * R + 1) ** 2) * q * q


def objective(R, w, p):
    return sum(a * dist2(p, v) for a, v in zip(w, vertices(R)))


def closed_mean(R, w):
    """Ordinary nonnegative-weight mean, independent of the greedy update."""
    normal = [w[0], R * R * w[1], R * R * w[2]]
    scores = [2 * a - sum(normal) for a in normal]
    best = max(range(3), key=lambda i: scores[i])
    return point(R * (w[1] + w[2]), max(Q(0), scores[best]), best)


def strip_comments(s):
    s = re.sub(r"/-.*?-/", "", s, flags=re.S)
    return re.sub(r"--[^\n]*", "", s)


def signatures(s):
    return {m.group(1): " ".join(m.group(2).split())
            for m in re.finditer(r"\btheorem\s+(\w+)\s+(.*?)\s*:=\s*by", s, re.S)}


def main():
    counts = {"geodesic_checks": 0, "strict_selection_checks": 0,
              "trajectory_steps": 0, "locus_optimum_checks": 0}
    points = [point(u, r, j) for u in [-2, 0, 3]
              for r in [0, Q(1, 2), 4] for j in range(3)]
    for p in points:
        for q in points:
            for s in [Q(0), Q(1, 7), Q(1, 2), Q(6, 7), Q(1)]:
                y = geo(p, q, s)
                assert y[1] >= 0
                assert dist2(p, y) == s * s * dist2(p, q)
                assert dist2(y, q) == (1-s) ** 2 * dist2(p, q)
                counts["geodesic_checks"] += 1
    for R in map(Q, [2, 3, 5, 10, 100]):
        vs = vertices(R)
        z, m = point(R, 2, 0), point(R, 0, 0)
        A = R * R + 1
        assert dist2(z, m) == 4 and dist2(z, vs[0]) == R * R + 1
        for j in range(11):
            q = Q(j, 10) / A
            x = stem(R, q)
            assert dist2(z, x) == f(R, q)
            assert geo(vs[0], vs[1], q) == x
            for s in [Q(1, 10000), Q(1, 102), Q(1, 12), Q(1, 3), Q(1, 2), Q(1)]:
                cand = [geo(x, v, s) for v in vs]
                assert cand[0] == stem(R, (1-s) * q)
                assert dist2(z, cand[0]) == f(R, (1-s) * q)
                assert all(dist2(z, cand[k]) == f(R, q+s*(1-q)) for k in [1, 2])
                assert all(dist2(z, cand[0]) < dist2(z, cand[k]) for k in [1, 2])
                counts["strict_selection_checks"] += 1
            for n in range(50):
                assert x == stem(R, q / (n+1))
                assert dist2(z, x) >= R * R + 1
                assert dist2(x, vs[0]) == (R * R + A * A) * q*q / (n+1)**2
                cand = [geo(x, v, Q(1, n+2)) for v in vs]
                costs = [dist2(z, y) for y in cand]
                assert costs.index(min(costs)) == 0
                x = cand[0]
                counts["trajectory_steps"] += 1
        wmid = [Q(0), Q(1, 2), Q(1, 2)]
        assert objective(R, wmid, m) == R ** 4
        for p in points:
            assert objective(R, wmid, p) >= R ** 4
        for denom in [3, 7, 12]:
            for a in range(denom+1):
                for b in range(denom+1-a):
                    w = [Q(a, denom), Q(b, denom), Q(denom-a-b, denom)]
                    mu = closed_mean(R, w)
                    assert dist2(z, mu) >= 4
                    assert all(objective(R, w, mu) <= objective(R, w, p) for p in points)
                    counts["locus_optimum_checks"] += 1
    lean = ROOT / "lean"
    challenge = (lean / "palomar/ProjectionFailure/Challenge.lean").read_text()
    solution = (lean / "palomar/ProjectionFailure/Solution.lean").read_text()
    proof = (lean / "ProjectionFailure/Main.lean").read_text()
    assert signatures(challenge) == signatures(solution)
    for name, sig in signatures(challenge).items():
        assert signatures(proof)[name] == sig, name
    definitions = (lean / "ProjectionFailure/Defs.lean").read_text()
    assert challenge.startswith(definitions + "\n")
    assert re.findall(r"^import\s+(.+)$", challenge, re.MULTILINE) == ["Mathlib"]
    for path in [lean / "ProjectionFailure/Defs.lean", lean / "ProjectionFailure/Main.lean",
                 lean / "palomar/ProjectionFailure/Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", strip_comments(path.read_text())), path
    config = json.loads((lean / "palomar/ProjectionFailure/comparator.json").read_text())
    assert config["theorem_names"] == ["ProjectionFailureChallenge."+x for x in signatures(challenge)]
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == len(signatures(challenge))
    report = {"status": "PASS", **counts, "aligned_challenge_targets": len(signatures(challenge)),
              "standalone_challenge_definitions_exact": True,
              "proof_holes_or_added_axioms_found": 0,
              "lean_compiled": False, "kernel_checked": False, "palomar_comparator_run": False,
              "scope": "Exact rational regression checks and source-level alignment only."}
    print(json.dumps(report, indent=2))
    (ROOT / "checks/verification.json").write_text(json.dumps(report, indent=2)+"\n")


if __name__ == "__main__":
    main()
