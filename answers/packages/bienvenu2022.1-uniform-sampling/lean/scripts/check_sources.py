#!/usr/bin/env python3
"""Static alignment/placeholder audit, deliberately not a Lean compiler."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "palomar/UniformSampling"
challenge = (PAL / "Challenge.lean").read_text()
solution = (PAL / "Solution.lean").read_text()
defs = (ROOT / "UniformSampling/Defs.lean").read_text()
canonical = (ROOT / "UniformSampling/Main.lean").read_text()
defs = defs[defs.index("namespace UniformSampling"):].strip()
copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
    "\n-- END SHARED DEFINITIONS", 1)[0].strip()
assert defs == copied, "independent definitions diverged"
targets = json.loads((PAL / "comparator.json").read_text())["theorem_names"]
for full_name in targets:
    name = full_name.split(".")[-1]
    pattern = rf"^theorem {name}\b[\s\S]*? :="
    assert re.search(pattern, challenge, re.M).group() == re.search(pattern, solution, re.M).group()
    assert re.search(pattern, challenge, re.M).group() == re.search(pattern, canonical, re.M).group()
for path in [*list((ROOT / "UniformSampling").glob("*.lean")), PAL / "Solution.lean"]:
    text = path.read_text()
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), path
print(json.dumps({"source_alignment": "passed", "targets": len(targets),
                  "solution_holes": 0, "new_axioms": 0,
                  "check_runs_lean": False}, indent=2))
