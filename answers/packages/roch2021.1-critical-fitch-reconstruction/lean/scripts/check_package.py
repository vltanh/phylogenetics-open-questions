#!/usr/bin/env python3
"""Static package checks. These do not compile Lean or establish kernel acceptance."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
core = (root / "CriticalFitch/Defs.lean").read_text()
main = (root / "CriticalFitch/Main.lean").read_text()
pal = root / "palomar/CriticalFitch"
challenge = (pal / "Challenge.lean").read_text()
solution = (pal / "Solution.lean").read_text()

def definitions(text):
    start = text.index("-- BEGIN SHARED DEFINITIONS")
    end = text.index("-- END SHARED DEFINITIONS")
    return text[start:end]

def statements(text):
    return dict(re.findall(r"^theorem (\w+)([\s\S]*?) := by", text, re.M))

assert definitions(core) == definitions(challenge)
assert statements(challenge) == statements(solution) == statements(main)
config = json.loads((pal / "comparator.json").read_text())
assert config["theorem_names"] == [
    "CriticalFitchChallenge." + n for n in statements(challenge)
]
for p in list((root / "CriticalFitch").glob("*.lean")) + [pal / "Solution.lean"]:
    name, text = p.name, p.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b", text), name
assert len(re.findall(r"\bsorry\b", challenge)) == len(statements(challenge))
print(f"PASS: identical definitions and {len(statements(challenge))} statement signatures")
print("PASS: no admissions or new axioms in library/Solution")
print("NOT RUN: Lean compilation, axiom elaboration, Comparator, NanoDa")
