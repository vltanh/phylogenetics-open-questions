#!/usr/bin/env python3
"""Check textual fidelity, not Lean elaboration or kernel validity."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
NAMES = ["frequency_certificate", "finite_sample_bound",
         "finite_sample_bound_exp", "sparse_sample_bound",
         "variable_threshold", "missing_second_moment", "competitor_bound", "optimal_competitor", "recovery_bound", "sample_size"]


def signature(text, name):
    begin = text.index("theorem " + name + " ")
    end = text.index(":= by", begin)
    return text[begin:end]


def without_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


defs = (ROOT / "SparseCompatibility/Defs.lean").read_text()
defs = defs[defs.index("namespace SparseCompatibility"):].strip()
challenge = (ROOT / "palomar/SparseCompatibility/Challenge.lean").read_text()
solution = (ROOT / "palomar/SparseCompatibility/Solution.lean").read_text()
shared = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
    "\n-- END SHARED DEFINITIONS", 1)[0].strip()
assert shared == defs, "Challenge definitions differ from Defs.lean"
assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
assert "import SparseCompatibility.Challenge" not in solution

for name in NAMES:
    file = "Certificate.lean" if name == "frequency_certificate" else "Main.lean"
    source = (ROOT / "SparseCompatibility" / file).read_text()
    expected = signature(source, name)
    assert signature(challenge, name) == expected, name + ": Challenge drift"
    assert signature(solution, name) == expected, name + ": Solution drift"

proof_files = list((ROOT / "SparseCompatibility").glob("*.lean")) + [
    ROOT / "palomar/SparseCompatibility/Solution.lean"]
for path in proof_files:
    text = without_comments(path.read_text())
    assert not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b", text), path
    assert not re.search(r"^\s*(axiom|constant|opaque)\b", text, re.M), path
assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(NAMES)
print("PASS: definitions, signatures, independent Challenge and source checks")
