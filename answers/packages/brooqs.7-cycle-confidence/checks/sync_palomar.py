"""Synchronize the self-contained Challenge with the registered Solution."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
theory = "CycleConfidence"
target = theory + "Challenge"
directory = lean / "palomar" / theory
definitions = (lean / theory / "Defs.lean").read_text()
solution = (directory / "Solution.lean").read_text()
opening = f"namespace {target}\n"
_, theorem_source = solution.split(opening, 1)
claims = re.sub(r"(?m)^  exact CycleConfidence\.[^\n]+$", "  sorry", theorem_source)
names = re.findall(r"(?m)^theorem (\w+)", claims)
config = json.loads((directory / "comparator.json").read_text())
assert [f"{target}.{name}" for name in names] == config["theorem_names"]
assert claims.count("\n  sorry\n") == len(names)
(directory / "Challenge.lean").write_text(definitions + "\n" + opening + claims)
