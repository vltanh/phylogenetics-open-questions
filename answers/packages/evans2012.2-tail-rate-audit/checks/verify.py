#!/usr/bin/env python3
"""Exact independent arithmetic checks and static correspondence checks.

Does not invoke Lean, a theorem prover, or Palomar Comparator.
"""
from fractions import Fraction as F
from itertools import permutations, product
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]

def mm(a, b):
    return [[sum(a[i][k]*b[k][j] for k in range(3)) for j in range(3)] for i in range(3)]

def det(a):
    total = F(0)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1, 3))
        total += sign * a[0][p[0]] * a[1][p[1]] * a[2][p[2]]
    return total

def scale(c, a):
    return [[c*v for v in row] for row in a]

def diag(v):
    return [[v[i] if i == j else F(0) for j in range(3)] for i in range(3)]

H = [[F(int(i == j)) - F(1, 3) for j in range(3)] for i in range(3)]
matrix_checks = determinant_checks = 0
for lam, eps in product([F(1,3), F(1), F(7,2)], [F(1,10), F(1,3), F(1,2), F(9,10), F(999,1000)]):
    depths = [lam*(1+eps/2), lam*(1-eps), lam*(1-eps)]
    assert all(d > 0 for d in depths)
    M = mm(mm(H, diag(depths)), H)
    explicit = [[2*lam/3, -lam/3, -lam/3],
        [-lam/3, 2*lam/3-lam*eps/2, -lam/3+lam*eps/2],
        [-lam/3, -lam/3+lam*eps/2, 2*lam/3-lam*eps/2]]
    assert M == explicit
    assert scale(F(1,2), mm(mm(H, diag([2*d for d in depths])), H)) == M
    matrix_checks += 1
    for t in [F(-3), F(-1), F(0), F(1,3), F(1), F(2), F(5)]:
        shifted = [[t*int(i == j)-M[i][j] for j in range(3)] for i in range(3)]
        assert det(shifted) == t*(t-lam)*(t-lam*(1-eps))
        determinant_checks += 1

envelope_checks = 0
for eta, delta in product([F(0), F(1,10), F(1,2), F(2)], repeat=2):
    for u, v in product([-1, 0, 1], repeat=2):
        assert abs((1+u*eta)*(1+v*delta)-1) <= eta+delta+eta*delta
        envelope_checks += 1

gap_checks = 0
for h, delta, p in product([F(1,100), F(1), F(100)], [F(1,100), F(1,2), F(2)], [F(0), F(1,3), F(1)]):
    s = min(F(1,2), delta*h/2)
    assert 0 < s*s < 1
    assert p/(h/s) < delta
    gap_checks += 1

def get_signature(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by\n", text, re.MULTILINE)
    assert match, name
    return match.group(0).split(" := by\n")[0]

def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]

mapping = json.loads((ROOT / "checks/theorems.json").read_text())
challenge = (ROOT / "lean/palomar/TailRate/Challenge.lean").read_text()
solution = (ROOT / "lean/palomar/TailRate/Solution.lean").read_text()
assert shared(challenge) == shared((ROOT / "lean/TailRate/Defs.lean").read_text())
assert "TailRate.Main" not in challenge and "TailRate.Transfer" not in challenge and "TailRate.Gap" not in challenge
for row in mapping:
    name = row['declaration'].split('.')[-1]
    source = (ROOT / "lean" / (row['module'].replace('.', '/') + '.lean')).read_text()
    assert get_signature(challenge, name) == get_signature(solution, name) == get_signature(source, name)
for path in (ROOT / "lean").rglob("*.lean"):
    if path.name == "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", path.read_text())) == len(mapping)
    else:
        assert not re.search(r"\b(?:sorry|admit|axiom)\b", path.read_text()), path
config = json.loads((ROOT / "lean/palomar/TailRate/comparator.json").read_text())
assert config['definition_names'] == []
assert config['theorem_names'] == [row['target'] for row in mapping]
result = {"positive_star_matrices": matrix_checks, "exact_characteristic_determinants": determinant_checks,
          "relative_error_compositions": envelope_checks, "gap_witnesses": gap_checks,
          "exact_source_challenge_solution_signatures": len(mapping), "shared_definitions_match": True,
          "proof_development_holes": 0, "lean_compiled": False, "comparator_run": False}
print(json.dumps(result, indent=2))
