#!/usr/bin/env python3
"""Check independent definitions and exact Challenge/Solution statement text."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "UltrametricPAM/Defs.lean").read_text()
defs = defs.split("namespace UltrametricPAM\n", 1)[1].rsplit("end UltrametricPAM", 1)[0].strip()
metric = (root / "UltrametricPAM/Metric.lean").read_text()
metric = metric.split("namespace UltrametricPAM\n", 1)[1].split("theorem selected_count_pos", 1)[0].strip()
placements = (root / "UltrametricPAM/Placements.lean").read_text()
placements = placements.split("namespace UltrametricPAM\n", 1)[1].split("theorem clipHeights_bound", 1)[0].strip()
challenge = (root / "palomar/UltrametricPAM/Challenge.lean").read_text()
solution = (root / "palomar/UltrametricPAM/Solution.lean").read_text()
copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("\n-- END SHARED DEFINITIONS", 1)[0]
assert copied == defs + "\n\n" + metric + "\n\n" + placements, "Challenge definitions differ from the library"
config = json.loads((root / "palomar/UltrametricPAM/comparator.json").read_text())
for qualified_name in config["theorem_names"]:
    name = qualified_name.split(".")[-1]
    def statement(text):
        start = text.index("theorem " + name + " ")
        end = text.index(" :=", start)
        return text[start:end]
    assert statement(challenge) == statement(solution), name
for path in list((root / "UltrametricPAM").glob("*.lean")) + [root / "palomar/UltrametricPAM/Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", path.read_text()), path
print(f"Definitions identical; {len(config['theorem_names'])} statements identical; no proof holes or extra axioms in library/Solution.")
