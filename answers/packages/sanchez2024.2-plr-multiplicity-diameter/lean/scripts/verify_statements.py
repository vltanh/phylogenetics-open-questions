#!/usr/bin/env python3
"""Check identical target signatures and the shared pure-definition boundary.

This is a source consistency check, not a replacement for Comparator or a kernel.
"""

from pathlib import Path
import json
import re


ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar/PLRDiameter"


def code_without_comments(text):
    """Remove Lean's nested block comments and line comments for source checks."""
    out = []
    i = depth = 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, "unclosed comment"
    return "".join(out)


def statements(path):
    return {m.group(1): re.sub(r"\s+", " ", m.group(0))
            for m in re.finditer(r"^theorem\s+(\w+)\b[\s\S]*? := by", path.read_text(), re.M)}


def main():
    challenge = statements(PALOMAR / "Challenge.lean")
    solution = statements(PALOMAR / "Solution.lean")
    config = json.loads((PALOMAR / "comparator.json").read_text())
    expected = {n.removeprefix("PLRDiameterChallenge.") for n in config["theorem_names"]}
    assert challenge.keys() == solution.keys() == expected
    assert challenge == solution, "Challenge and Solution target signatures differ"
    visited = set()

    def check_module(name):
        if name in visited or not name.startswith("PLRDiameter."):
            return
        visited.add(name)
        text = code_without_comments((ROOT / (name.replace(".", "/") + ".lean")).read_text())
        assert not re.search(r"^\s*(theorem|lemma|axiom)\s", text, re.M), name
        assert not re.search(r"\bsorry\b", text), name
        for imported in re.findall(r"^public import (\S+)", text, re.M):
            check_module(imported)

    for name in re.findall(r"^public import (\S+)", (PALOMAR / "Challenge.lean").read_text(), re.M):
        check_module(name)
    for source in [*sorted((ROOT / "PLRDiameter").glob("*.lean")), PALOMAR / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit)\b|^\s*axiom\s", code_without_comments(source.read_text()), re.M), source
    print(f"Passed {len(expected)} identical target signatures; {len(visited)} shared definition modules contain no named theorem, axiom, or hole.")


if __name__ == "__main__":
    main()
