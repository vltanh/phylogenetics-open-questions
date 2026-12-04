#!/usr/bin/env python3
"""Textual definition/statement fidelity and proof-hole audit; never invokes Lean."""
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "ThinBinets/Defs.lean").read_text()
challenge = (root / "palomar/ThinBinets/Challenge.lean").read_text()
solution = (root / "palomar/ThinBinets/Solution.lean").read_text()
library = "\n".join(p.read_text() for p in (root / "ThinBinets").glob("*.lean"))
marker1, marker2 = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"

def shared(text):
    return text.split(marker1, 1)[1].split(marker2, 1)[0]

assert shared(defs) == shared(challenge), "Challenge definitions diverged"
config = json.loads((root / "palomar/ThinBinets/comparator.json").read_text())
for full in config["theorem_names"]:
    name = full.split(".")[-1]
    pattern = r"theorem " + name + r"\b([\s\S]*?) := by"
    declarations = [re.search(pattern, text) for text in (challenge, solution, library)]
    assert all(declarations), name
    assert len({m.group(1) for m in declarations}) == 1, f"Statement differs: {name}"
for p in list((root / "ThinBinets").glob("*.lean")) + [root / "palomar/ThinBinets/Solution.lean"]:
    text = re.sub(r"/-[\s\S]*?-/", "", p.read_text())
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom)\b", text), p
assert len(re.findall(r"\bsorry\b", challenge)) == len(config["theorem_names"])
print(f"Aligned shared definitions and {len(config['theorem_names'])} exact statements; the library and Solution contain no proof admissions.")
