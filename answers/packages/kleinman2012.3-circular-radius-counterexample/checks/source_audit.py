#!/usr/bin/env python3
"""Static definition/signature/package audit; never invokes Lean."""
from pathlib import Path
import json, re, subprocess, sys
root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/CircularRadius"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)
challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
def signatures(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    return {name: " ".join(sig.split()) for name, sig in
            re.findall(r"\btheorem\s+(\w+)\b([\s\S]*?)\s*:=", text)}
c, s = signatures(challenge), signatures(solution)
assert c == s and len(c) == 8, "Expected eight identical Challenge/Solution signatures"
config = json.loads((pal / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"CircularRadiusChallenge." + n for n in c}
assert re.findall(r"^(?:public )?import (.+)$", challenge, re.M) == ["Mathlib"]
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
source = "\n".join(p.read_text() for p in (lean / "CircularRadius").rglob("*.lean"))
core = signatures(source)
for name in c:
    assert c[name] == core[name], f"Core signature differs: {name}"
    assert re.search(r"\btheorem\s+" + name + r"\b", source), name
for path in lean.rglob("*.lean"):
    text = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    if path == pal / "Challenge.lean":
        assert len(re.findall(r"\bsorry\b", text)) == 8
    else:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx)\b", text), path
for name in ("docs/paper.tex", "docs/paper.pdf", "checks/verification.json", "lean/lakefile.toml",
             "lean/lean-toolchain", "lean/lake-manifest.json", "lean/palomar/CircularRadius/formalization.yaml"):
    path = root / name
    assert path.is_file() and path.stat().st_size, path
print("PASS: eight target signatures, genuine copied definitions, hole/axiom scan, and package files")
print("Runtime verification is recorded separately in checks/integration-verification.json")
