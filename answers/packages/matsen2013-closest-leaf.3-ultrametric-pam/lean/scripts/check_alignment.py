#!/usr/bin/env python3
"""Check independent definitions and exact Challenge/Solution statement text."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
defs_source = (root / "UltrametricPAM/Defs.lean").read_text()
defs = defs_source.split("namespace UltrametricPAM\n", 1)[1].rsplit("end UltrametricPAM", 1)[0].strip()
challenge = (root / "palomar/UltrametricPAM/Challenge.lean").read_text()
solution = (root / "palomar/UltrametricPAM/Solution.lean").read_text()
assert re.findall(r"^import .+$", defs_source, re.M) == re.findall(r"^import .+$", challenge, re.M), "Independent definition imports differ"
copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("\n-- END SHARED DEFINITIONS", 1)[0]
assert copied == defs, "Challenge definitions differ from the library"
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
