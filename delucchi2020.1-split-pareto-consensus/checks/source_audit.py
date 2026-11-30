#!/usr/bin/env python3
"""Static three-way statement, definition and packaging audit; never invokes Lean."""
from pathlib import Path
import json, re, subprocess, sys
root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/SplitConsensus"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)
def clean(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)
def signatures(text):
    return {name: " ".join(sig.split()) for name, sig in
            re.findall(r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=", clean(text))}
challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
c, s = signatures(challenge), signatures(solution)
assert c == s and len(c) == 16, "Expected 16 matching Challenge/Solution signatures"
config = json.loads((pal / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"SplitConsensusChallenge." + n for n in c}
assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
assert re.findall(r"^import (.+)$", solution, re.M) == ["SplitConsensus.Examples"]
context = "variable {α : Type*} [Fintype α] [DecidableEq α]"
assert context in challenge and context in solution
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
source = "\n".join(p.read_text() for p in (lean / "SplitConsensus").glob("*.lean"))
core = signatures(source)
for name in c:
    assert c[name] == core[name], f"Core signature differs: {name}"
for path in lean.rglob("*.lean"):
    text = clean(path.read_text())
    if path == pal / "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", text)) == 16
    else:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", text), path
for name in ("docs/paper.tex", "docs/paper.pdf", "checks/verification.json", "lean/lakefile.toml",
             "lean/lean-toolchain", "lean/lake-manifest.json", "lean/palomar/SplitConsensus/formalization.yaml"):
    path = root / name
    assert path.is_file() and path.stat().st_size, path
print("PASS: 16 three-way signatures, genuine copied definitions, hole/axiom scan and package files")
print("Lean, kernel axiom audit, Comparator and NanoDa: NOT RUN")
