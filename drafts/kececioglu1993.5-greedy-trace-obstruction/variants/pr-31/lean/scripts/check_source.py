#!/usr/bin/env python3
"""Static synchronization checks. This script does NOT compile or verify Lean."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
definitions = (root / "GreedyTrace/Defs.lean").read_text()
main = (root / "GreedyTrace/Main.lean").read_text()
challenge = (root / "palomar/GreedyTrace/Challenge.lean").read_text()
solution = (root / "palomar/GreedyTrace/Solution.lean").read_text()
assert challenge.startswith(definitions + "\nnamespace GreedyTraceChallenge\n")
assert challenge.split("namespace GreedyTraceChallenge", 1)[0].count("import ") == 1
assert "import Mathlib" in challenge

def headers(text):
    return {m.group(1): " ".join(m.group(0).split())
            for m in re.finditer(r"^theorem (\w+)[\s\S]*? := by", text, re.M)}

assert headers(main) == headers(challenge) == headers(solution)
config = json.loads((root / "palomar/GreedyTrace/comparator.json").read_text())
assert config["theorem_names"] == ["GreedyTraceChallenge." + n for n in headers(main)]
for path in list((root / "GreedyTrace").glob("*.lean")) + [root / "palomar/GreedyTrace/Solution.lean"]:
    text = path.read_text()
    assert not re.search(r"\b(?:sorry|admit|axiom)\b", text), path
assert len(re.findall(r"^  sorry$", challenge, re.M)) == len(headers(main)) == 12
print("12 theorem headers and verbatim independent definitions synchronized; no implementation holes.")
print("Static source checks only: Lean compilation and kernel checks were not run.")
