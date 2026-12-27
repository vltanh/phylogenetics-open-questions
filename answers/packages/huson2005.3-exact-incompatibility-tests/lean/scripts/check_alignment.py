#!/usr/bin/env python3
"""Check independent Challenge definitions and exact declaration-header agreement.

This is a textual fidelity check. It does not run Lean or certify elaboration.
"""
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "SplitTest/Defs.lean").read_text()
challenge = (root / "palomar/SplitTest/Challenge.lean").read_text()
solution = (root / "palomar/SplitTest/Solution.lean").read_text()
marker1, marker2 = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"
def shared(text):
    return text.split(marker1, 1)[1].split(marker2, 1)[0]
assert shared(defs) == shared(challenge), "Challenge definitions diverged"
config = json.loads((root / "palomar/SplitTest/comparator.json").read_text())
for full in config["theorem_names"]:
    name = full.split(".")[-1]
    pattern = r"theorem " + name + r"\b([\s\S]*?) := by"
    ch = re.search(pattern, challenge)
    sol = re.search(pattern, solution)
    assert ch and sol, name
    assert ch.group(1) == sol.group(1), f"Statement differs: {name}"
for p in list((root / "SplitTest").glob("*.lean")) + [root / "palomar/SplitTest/Solution.lean"]:
    text = p.read_text()
    # Strip Lean comments before auditing executable source.
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom)\b", text), p
assert len(re.findall(r"\bsorry\b", challenge)) == len(config["theorem_names"])
print(f"Aligned shared definitions and {len(config['theorem_names'])} exact statements; no proof holes; see current executed kernel evidence in docs/AUDIT.md.")
