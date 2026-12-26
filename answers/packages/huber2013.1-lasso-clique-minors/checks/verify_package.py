#!/usr/bin/env python3
"""Source and package alignment audit. Does not compile Lean."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/LassoMinors"
subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
challenge = (PAL / "Challenge.lean").read_text()
solution = (PAL / "Solution.lean").read_text()
config = json.loads((PAL / "comparator.json").read_text())


def declarations(text):
    return {name: " ".join(sig.split()) for name, sig in
            re.findall(r"\btheorem\s+(\w+)\s+(.*?)\s*:=\s*by", text, re.S)}


c, s = declarations(challenge), declarations(solution)
assert c == s, "Challenge and Solution signatures differ"
assert len(c) == 8
assert set(config["theorem_names"]) == {"LassoMinorsChallenge." + x for x in c}
assert "import LassoMinors" not in challenge
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
for path in LEAN.rglob("*.lean"):
    if path == PAL / "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", path.read_text())) == 8
        continue
    text = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), path
    assert not re.search(r"\b(native_decide|sorryAx)\b", text), path
source = "\n".join(p.read_text() for p in (LEAN / "LassoMinors").glob("*.lean"))
for name in c:
    assert re.search(r"\btheorem\s+" + name + r"\b", source), name
for name in ("connected_union", "tree_connected", "extend_tree", "enlargeModel"):
    assert name in source
for path in (ROOT / "docs/paper.pdf", ROOT / "docs/paper.tex",
             PAL / "formalization.yaml", LEAN / "lake-manifest.json"):
    assert path.is_file() and path.stat().st_size > 0, path
print("PASS: eight signatures, copied definitions, proof-hole scan, target map, required artifacts")
print("Source checks complete. Use Lake and Comparator to check the proofs.")
