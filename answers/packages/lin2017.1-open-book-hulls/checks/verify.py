#!/usr/bin/env python3
"""Exact rational checks and source audits; this does not invoke Lean."""
from fractions import Fraction as F
from itertools import product
import json
from pathlib import Path
import random
import re
import subprocess
import sys

from hull import (crossing, crossing_mixture_certificate, generators, membership_lp,
                  mixture, reference_membership, verify_farkas, verify_feasible)

ROOT = Path(__file__).resolve().parent.parent
rng = random.Random(20261129)


def weights(n):
    raw = [rng.randrange(1, 10) for _ in range(n)]
    total = sum(raw)
    return tuple(F(z, total) for z in raw)


def main():
    counts = {"binary_mixture_identities": 0, "crossing_closure_certificates": 0,
              "exact_membership_examples": 0, "farkas_certificates": 0}
    for d in range(5):
        for _ in range(200):
            p = tuple(F(rng.randrange(-5, 6)) for _ in range(d)) + (F(rng.randrange(5)),)
            u = tuple(F(rng.randrange(-5, 6)) for _ in range(d)) + (F(rng.randrange(5)),)
            q = tuple(F(rng.randrange(-5, 6)) for _ in range(d)) + (F(rng.randrange(1, 6)),)
            a = F(rng.randrange(11), 10)
            b = 1 - a
            D = a * p[-1] + b * u[-1] + q[-1]
            lhs = crossing(mixture((p, u), (a, b)), q)
            rhs = mixture((crossing(p, q), crossing(u, q)),
                          (a * (p[-1] + q[-1]) / D, b * (u[-1] + q[-1]) / D))
            assert lhs == rhs
            counts["binary_mixture_identities"] += 1
    for d in range(5):
        for _ in range(50):
            k, m = rng.randrange(2, 6), rng.randrange(3, 10)
            data = {"pages": k, "points": [
                {"page": a % k, "coordinates": [rng.randrange(-4, 5) for _ in range(d)] +
                 [rng.randrange(1, 6) if a < 2 else rng.randrange(6)]}
                for a in range(m)]}
            seeds, pages = generators(data)
            assert all(len(gs) <= m + m * m for gs in pages)
            for i, j in product(range(k), repeat=2):
                if i == j or not pages[i] or not pages[j]:
                    continue
                lw, rw = weights(len(pages[i])), weights(len(pages[j]))
                if mixture(pages[i], lw)[-1] + mixture(pages[j], rw)[-1] == 0:
                    continue
                cert = crossing_mixture_certificate(pages[i], lw, pages[j], rw, seeds)
                assert sum(cert.values()) == 1
                counts["crossing_closure_certificates"] += 1
    data = json.loads(ROOT.joinpath("checks/example.json").read_text())
    seeds, pages = generators(data)
    assert set(seeds) == {(F(1), F(0), F(0)), (F(0), F(1), F(0)), (F(1), F(1), F(0))}
    for page in range(3):
        assert len(pages[page]) == 4
        # Four affine-independent vertices: tetrahedra in the respective pages.
        from hull import unique_solution
        A, b = membership_lp(pages[page], mixture(pages[page], (F(1, 4),) * 4))
        assert unique_solution(A, b) == (F(1, 4),) * 4
        cert = reference_membership(pages[page], b[1:])
        assert cert is not None and verify_feasible(A, b, cert)
        counts["exact_membership_examples"] += 1
    A, b = membership_lp(pages[0], (0, 0, 2))
    assert reference_membership(pages[0], (0, 0, 2)) is None
    assert verify_farkas(A, b, (F(1), F(0), F(0), F(-1)))
    counts["farkas_certificates"] += 1
    for data in [
        {"pages": 3, "points": []},
        {"pages": 1, "points": [{"page": 0, "coordinates": [0, 1]}]},
        {"pages": 3, "points": [{"page": 0, "coordinates": [0, 0]},
                                 {"page": 2, "coordinates": [2, 0]}]},
        {"pages": 3, "points": [{"page": 1, "coordinates": [0, 2]},
                                 {"page": 1, "coordinates": [2, 4]}]},
    ]:
        z, ps = generators(data)
        for i, gs in enumerate(ps):
            for p in gs:
                assert reference_membership(gs, p) is not None
                counts["exact_membership_examples"] += 1
    proof_files = list(ROOT.joinpath("lean/OpenBookHulls").glob("*.lean")) + [
        ROOT / "lean/palomar/OpenBookHulls/Solution.lean"]
    for path in proof_files:
        text = path.read_text()
        text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), path
    subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"],
                   check=True, stdout=subprocess.PIPE, text=True)
    counts["proof_files_without_holes_or_added_axioms"] = len(proof_files)
    counts["challenge_definitions_synchronized"] = True
    counts["lean_compilation_performed"] = False
    ROOT.joinpath("checks/results.json").write_text(json.dumps(counts, indent=2) + "\n")
    print(json.dumps(counts, indent=2))


if __name__ == "__main__":
    main()
