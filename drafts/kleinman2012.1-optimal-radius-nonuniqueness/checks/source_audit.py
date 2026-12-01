#!/usr/bin/env python3
"""Static definition/signature/package audit; never invokes Lean."""
from pathlib import Path
import json, re, subprocess, sys
root = Path(__file__).resolve().parents[1]
lean = root / "lean"
pal = lean / "palomar/RadiusNonuniqueness"
subprocess.run([sys.executable, str(lean / "scripts/sync_challenge_defs.py"), "--check"], check=True)
challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()
def signatures(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    result = {}
    for match in re.finditer(r"\btheorem\s+(\w+)\b", text):
        depth, i = 0, match.end()
        while i < len(text):
            if text[i:i+2] == ":=" and depth == 0:
                result[match.group(1)] = " ".join(text[match.end():i].split())
                break
            if text[i] in "([{":
                depth += 1
            elif text[i] in ")]}":
                depth -= 1
            i += 1
        else:
            raise AssertionError("Missing theorem body: " + match.group(1))
    return result

c, s = signatures(challenge), signatures(solution)
assert c == s and len(c) == 8, "Expected eight identical Challenge/Solution signatures"
config = json.loads((pal / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"RadiusNonuniquenessChallenge." + n for n in c}
assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
source = "\n".join(p.read_text() for p in (lean / "RadiusNonuniqueness").rglob("*.lean"))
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
             "lean/lean-toolchain", "lean/lake-manifest.json", "lean/palomar/RadiusNonuniqueness/formalization.yaml"):
    path = root / name
    assert path.is_file() and path.stat().st_size, path
print("PASS: eight target signatures, genuine copied definitions, hole/axiom scan, and package files")
print("This static audit does not invoke Lean; runtime verification is recorded separately.")
