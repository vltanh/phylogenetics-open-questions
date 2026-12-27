#!/usr/bin/env python3
"""Build standalone matching Challenge/Solution files without running Lean."""
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
MODULES = ["Defs", "Compression", "Attainment", "Algorithm"]
combined = "import Mathlib\n\n"
for name in MODULES:
    text = (ROOT / f"lean/TwoLine/{name}.lean").read_text()
    text = re.sub(r"^import .*\n", "", text, flags=re.M)
    combined += text.replace("namespace TwoLine", "namespace TwoLineChallenge").replace(
        "end TwoLine", "end TwoLineChallenge") + "\n"

# All proof-bearing theorem declarations are independent comparator targets.
# Definitions, including constructive structure values, remain byte-identical.
lines = combined.splitlines(keepends=True)
targets = []
out = []
i = 0
while i < len(lines):
    if not lines[i].startswith("theorem "):
        out.append(lines[i])
        i += 1
        continue
    first = i
    name = re.match(r"theorem ([^\s({]+)", lines[i]).group(1)
    targets.append("TwoLineChallenge." + name)
    j = i
    while ":= by" not in lines[j]:
        j += 1
    out.extend(lines[first:j])
    out.append(lines[j].split(":= by", 1)[0] + ":= by\n  sorry\n\n")
    i = j + 1
    while i < len(lines) and (lines[i].startswith((" ", "\t")) or not lines[i].strip()):
        i += 1

target = ROOT / "lean/palomar/TwoLine"
target.mkdir(parents=True, exist_ok=True)
(target / "Solution.lean").write_text(combined)
(target / "Challenge.lean").write_text("".join(out))
(target / "comparator.json").write_text(json.dumps({
    "challenge_module": "TwoLine.Challenge",
    "solution_module": "TwoLine.Solution",
    "theorem_names": targets,
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}, indent=2) + "\n")
(ROOT / "lean/scripts/Audit.lean").write_text(
    "import TwoLine\n\n" + "\n".join(
        "#print axioms " + name.replace("TwoLineChallenge.", "TwoLine.") for name in targets
    ) + "\n")
print(json.dumps({"targets": len(targets), "standalone_modules": 2}))
