#!/usr/bin/env python3
"""Static statement and source-boundary checks; does not run Lean."""
import json
import re
from pathlib import Path

root = Path(__file__).resolve().parents[1]
directory = root / "palomar/ConfidenceQDS"
config = json.loads((directory / "comparator.json").read_text())
challenge = (directory / "Challenge.lean").read_text()
solution = (directory / "Solution.lean").read_text()
assert re.findall(r"^import (.+)$", challenge, re.M) == ["ConfidenceQDS.Defs"]
defs = (root / "ConfidenceQDS/Defs.lean").read_text()
assert re.findall(r"^import (.+)$", defs, re.M) == ["Mathlib"]
assert not re.search(r"^\s*(?:theorem|lemma|axiom)\s", defs, re.M)


def statement(text, name):
    start = re.search(r"^theorem " + re.escape(name) + r"\b", text, re.M).start()
    return " ".join(text[start:text.index(":= by", start)].split())


for full_name in config["theorem_names"]:
    name = full_name.rsplit(".", 1)[1]
    assert statement(challenge, name) == statement(solution, name), name

for p in list((root / "ConfidenceQDS").glob("*.lean")) + [directory / "Solution.lean"]:
    text = p.read_text()
    # Strip comments before checking actual declarations/proof tokens.
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe)\b", text), p
print(f"PASS: {len(config['theorem_names'])} exact statement pairs; pure Challenge imports; no proof holes.")
print("Lean build, axiom audit, Comparator, and kernels: NOT RUN.")
