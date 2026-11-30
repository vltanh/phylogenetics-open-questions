#!/usr/bin/env python3
"""Source-only checks; this does not compile Lean or run Comparator."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "QuartetSignatures/Defs.lean").read_text()
main = (root / "QuartetSignatures/Main.lean").read_text()
base = root / "palomar/QuartetSignatures"
challenge = (base / "Challenge.lean").read_text()
solution = (base / "Solution.lean").read_text()
config = json.loads((base / "comparator.json").read_text())
assert challenge.split("\n-- BEGIN CHALLENGE STATEMENTS")[0] == defs
for full in config["theorem_names"]:
    name = full.split(".")[-1]
    statements = [re.search(r"theorem " + name + r"\b[\s\S]*?(?= := by)", s).group(0)
                  for s in (main, challenge, solution)]
    assert len(set(statements)) == 1, name
for text in (defs, main, solution):
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text)
assert len(re.findall(r"\bsorry\b", challenge)) == len(config["theorem_names"])
assert re.findall(r"^import (.*)$", challenge, re.M) == ["Mathlib"]
print(f"Source audit passed: identical definitions; {len(config['theorem_names'])} identical statements; no implementation placeholders.")
print("Lean elaboration, kernel checks, axiom output and Comparator remain unrun.")
