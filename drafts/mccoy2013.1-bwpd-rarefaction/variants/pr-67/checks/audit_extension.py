#!/usr/bin/env python3
"""Source integrity checks; this is not a Lean elaboration or kernel check."""
from pathlib import Path
import hashlib, re, subprocess, sys
ROOT = Path(__file__).resolve().parents[1]
BASELINE = {'Defs': 'ee2255b4123f5e99e00625941603125c9a7c0ad504cc3efeec8bdb15186fb7c9', 'Main': 'b81fa344593e376bbd5cc06d515be693699a3e813ac00b39aa418250316d402c', 'Mean': '82a5eb862352261342bcec3d33d081808505108ea5fa01c51ba99a3fe23ad679', 'Bias': 'ddcd26ea3f58417313d22ab788f19f505e2adaa1970b9e5f304e96bd12c814c2', 'Depth': 'd79365c03744c2de3b0d7ab2fb873f90fec069b1788a95f822008b98a1a75197', 'BalanceOne': '0eb7768b9105639cf0efb680d04fd3cb3fcc36734398cd655930f31b7f55ec91'}
for name, expected in BASELINE.items():
    actual = hashlib.sha256((ROOT / f"lean/Rarefaction/{name}.lean").read_bytes()).hexdigest()
    assert actual == expected, f"Previously verified module changed: {name}"
for name in ["CovarianceDefs", "CovarianceCounting", "Covariance", "Tail"]:
    src = (ROOT / f"lean/Rarefaction/{name}.lean").read_text()
    src = re.sub(r"/\-.*?\-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", src), name
challenge = (ROOT / "lean/palomar/Rarefaction/Challenge.lean").read_text()
solution = (ROOT / "lean/palomar/Rarefaction/Solution.lean").read_text()
assert [line for line in challenge.splitlines() if line.startswith("import ")] == [
    "import Rarefaction.CovarianceDefs"
]
for module, allowed in [
    ("Defs", set()),
    ("CovarianceDefs", {"Rarefaction.Defs"}),
]:
    source = (ROOT / f"lean/Rarefaction/{module}.lean").read_text()
    imports = {line.split()[1] for line in source.splitlines() if line.startswith("import ")}
    assert {name for name in imports if not name.startswith("Mathlib")} == allowed
    assert not re.search(r"^(theorem|lemma)\s", source, re.M), module
assert ".Challenge" not in solution
assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge.py"), "--check"], check=True)
print("PASS: six prior source hashes preserved; four new modules have no proof holes/custom axioms; 22 targets synchronized.")
