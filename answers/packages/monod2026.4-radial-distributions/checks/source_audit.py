#!/usr/bin/env python3
"""Literal source fidelity audit. This does not elaborate Lean or run Comparator."""
from pathlib import Path
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar/RadialDistributions"
challenge = (PALOMAR / "Challenge.lean").read_text()
solution = (PALOMAR / "Solution.lean").read_text()
config = json.loads((PALOMAR / "comparator.json").read_text())
names = [name.rsplit(".", 1)[1] for name in config["theorem_names"]]


def signature(text, name):
    start = text.index("theorem " + name + " ")
    return text[start:text.index(" := by", start)]


for name in names:
    expected = signature(challenge, name)
    assert expected == signature(solution, name), name
    matches = [signature(file.read_text(), name)
               for file in (LEAN / "RadialDistributions").glob("*.lean")
               if "theorem " + name + " " in file.read_text()]
    assert matches == [expected], name
for file in list((LEAN / "RadialDistributions").glob("*.lean")) + [PALOMAR / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", file.read_text()), file
assert challenge.count("  sorry") == len(names)
assert "import RadialDistributions" not in challenge
prefix = lambda text: text.split("section GeometryTargets")[0].strip()
shared, bridge = solution.split("private theorem historyCount_eq", 1)
assert bridge.split("section GeometryTargets", 1)[0].count("theorem") == 0
assert prefix(challenge) == prefix(shared.replace("import RadialDistributions.Center", "import Mathlib"))
for section in ["Geometry", "Cubes", "Chambers", "Atlas", "Radial", "Histories", "Center"]:
    head = "section " + section + "Targets"
    tail = "theorem "
    before_c = challenge.split(head)[1].split(tail)[0]
    before_s = solution.split(head)[1].split(tail)[0]
    assert before_c == before_s, section
print(json.dumps({"targets": len(names), "literal_statement_alignment": True,
                  "independent_challenge_definitions": True,
                  "ambient_binders_matched": True,
                  "library_solution_holes": 0}, indent=2))
