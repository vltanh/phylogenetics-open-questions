#!/usr/bin/env python3
"""Static statement, pin and package audit. Does not invoke Lean/Lake."""
from pathlib import Path
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/BoundedReconstruction"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)

def uncomment(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)

def signatures(text):
    text = uncomment(text)
    result = {}
    for name, signature in re.findall(r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=", text):
        assert not re.search(r"\b(theorem|def|lemma)\b", signature), "Crossed a declaration"
        assert name not in result, f"Repeated theorem: {name}"
        result[name] = " ".join(signature.split())
    return result

challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
c, s = signatures(challenge), signatures(solution)
core = signatures((lean / "BoundedReconstruction/Public.lean").read_text())
assert c == s == core and len(c) == 12, "Expected twelve exact public signatures"
config = json.loads((pal / "comparator.json").read_text())
assert config["theorem_names"] == ["BoundedReconstructionChallenge." + name for name in c]
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
assert re.findall(r"^import (.+)$", challenge, flags=re.M) == ["Mathlib"]
assert "BoundedReconstruction.Challenge" not in solution
for path in lean.rglob("*.lean"):
    if ".lake" in path.relative_to(lean).parts:
        continue
    text = uncomment(path.read_text())
    if path == pal / "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", text)) == 12
    else:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", text), path
manifest = json.loads((lean / "lake-manifest.json").read_text())
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert (lean / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
for name in (
    "README.md", "docs/paper.tex", "docs/paper.pdf", "checks/verification.json",
    "docs/SELECTION.md", "docs/RESEARCH_CHECKPOINT.md", "docs/AUDIT.md",
    "docs/LOWER_BOUND.md", "lean/lakefile.toml",
    "lean/palomar/BoundedReconstruction/formalization.yaml",
):
    path = root / name
    assert path.is_file() and path.stat().st_size, name
print("PASS: twelve exact Public/Challenge/Solution signatures, definition copies, pins and proof-hole scan")
print("This check only inspects source files.")
