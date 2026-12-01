#!/usr/bin/env python3
"""Textual statement audit, independent of Lean Comparator."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
targets = json.loads((ROOT / "scripts/targets.json").read_text())
challenge = (ROOT / "palomar/Padding/Challenge.lean").read_text()
solution = (ROOT / "palomar/Padding/Solution.lean").read_text()

def statement(text, name):
    return re.search(r"(?m)^theorem "+name+r"\b[\s\S]*?(?= := by)", text).group(0)

for module, name, _ in targets:
    library = (ROOT / f"Padding/{module}.lean").read_text()
    assert statement(library, name) == statement(challenge, name) == statement(solution, name), name
assert re.findall(r"^import (.*)$", challenge, re.MULTILINE) == ["Padding.Defs"]
assert challenge.count("  sorry\n") == len(targets)
print(f"All {len(targets)} library/Challenge/Solution statements match exactly.")
