#!/usr/bin/env python3
"""Check source-package separation and statement alignment without compiling."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
targets = json.loads((root / "scripts/targets.json").read_text())
challenge = (root / "palomar/SDMGauges/Challenge.lean").read_text()
solution = (root / "palomar/SDMGauges/Solution.lean").read_text()
assert re.findall(r"(?m)^import (.+)$", challenge) == ["SDMGauges.Defs"]
assert re.findall(r"(?m)^import (.+)$", (root / "SDMGauges/Defs.lean").read_text()) == ["Mathlib"]

def header(text, name):
    result = re.search(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
    assert result, name
    return re.sub(r"\s+", " ", result.group())

for target in targets:
    name = target["name"]
    proof = (root / "SDMGauges" / (target["module"] + ".lean")).read_text()
    assert header(proof, name) == header(challenge, name) == header(solution, name), name

for path in list((root / "SDMGauges").glob("*.lean")) + [root / "palomar/SDMGauges/Solution.lean"]:
    text = path.read_text()
    without_comments = re.sub(r"/\-[\s\S]*?\-/|--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", without_comments), str(path)

comparator = json.loads((root / "palomar/SDMGauges/comparator.json").read_text())
assert comparator["theorem_names"] == ["SDMGaugesChallenge." + t["name"] for t in targets]
assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
print(f"PASS: {len(targets)} matching statements; pure Challenge imports; no proof holes or custom axioms.")
print("Lean compilation, axiom audit, and comparator execution were not run.")
