#!/usr/bin/env python3
"""Static package/statement audit. No Lean, Lake or Comparator invocation."""
from pathlib import Path
import json
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/CherryBoundary"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)

def uncomment(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)

def signatures(text):
    text = uncomment(text)
    result = {}
    for name, sig in re.findall(r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=", text):
        assert not re.search(r"\b(theorem|def|lemma)\b", sig), "Crossed a declaration"
        assert name not in result, f"Repeated theorem: {name}"
        result[name] = " ".join(sig.split())
    return result

challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
c, s = signatures(challenge), signatures(solution)
assert c == s and len(c) == 9, "Expected nine matching theorem signatures"
source = "\n".join(p.read_text() for p in (lean / "CherryBoundary").glob("*.lean"))
core = signatures(source)
for name, signature in c.items():
    assert core[name] == signature, f"Core/Challenge signature mismatch: {name}"
    assert signature.startswith("{α : Type}"), "Target binders must be explicit"
config = json.loads((pal / "comparator.json").read_text())
assert config["theorem_names"] == ["CherryBoundaryChallenge." + name for name in c]
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
assert re.findall(r"^public import (.+)$", challenge, flags=re.M) == ["Mathlib"]
for path in lean.rglob("*.lean"):
    text = uncomment(path.read_text())
    if path == pal / "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", text)) == 9
    else:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", text), path
for name in ("docs/paper.tex", "docs/paper.pdf", "checks/verification.json", "lean/lakefile.toml",
             "lean/lean-toolchain", "lean/lake-manifest.json", "docs/SELECTION.md",
             "docs/RESEARCH_CHECKPOINT.md", "docs/AUDIT.md",
             "lean/palomar/CherryBoundary/formalization.yaml"):
    path = root / name
    assert path.is_file() and path.stat().st_size, name
print("PASS: nine exact core/Challenge/Solution signatures, proof-hole scan, package files")
print("Lean, kernel axiom audit and Comparator: NOT RUN")
