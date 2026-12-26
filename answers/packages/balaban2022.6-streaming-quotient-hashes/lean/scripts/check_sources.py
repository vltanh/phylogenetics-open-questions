#!/usr/bin/env python3
"""Check independent statements, copied definitions, proof replay, and proof holes.

This is a SOURCE check. It does not elaborate Lean, audit runtime axiom
dependencies, run Comparator, or invoke NanoDa.
"""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def block(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS\n", 1)[0]


def entries(text):
    return [(name, full.split(" := by", 1)[0].strip(), full.split(" := by", 1)[1].strip())
            for full, name in re.findall(r"(theorem\s+(\w+)\b.*?)(?=\ntheorem\s|\nend\s|\Z)", text, re.S)]


def main():
    definitions = (ROOT / "QuotientHash/Defs.lean").read_text()
    library = (ROOT / "QuotientHash/Main.lean").read_text()
    challenge = (ROOT / "palomar/QuotientHash/Challenge.lean").read_text()
    solution = (ROOT / "palomar/QuotientHash/Solution.lean").read_text()
    assert block(definitions) == block(challenge), "Definition copy differs"
    assert "import QuotientHash" not in challenge, "Challenge imports development"
    original, posed, replayed = entries(library), entries(challenge), entries(solution)
    assert [(n, s) for n, s, _ in original] == [(n, s) for n, s, _ in posed]
    assert original == replayed, "Proof source replay differs"
    assert all(p == "sorry" for _, _, p in posed), "Unexpected Challenge proof"
    for name, text in (("Defs", definitions), ("Main", library), ("Solution", solution)):
        assert not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by)\b", text), name
    config = json.loads((ROOT / "palomar/QuotientHash/comparator.json").read_text())
    assert config["theorem_names"] == ["QuotientHashChallenge." + n for n, _, _ in original]
    assert json.loads((ROOT / "targets.json").read_text()) == [n for n, _, _ in original]
    print(f"PASS: {len(original)} identical independent target signatures; copied definitions; "
          "exact proof replay; no proof-development holes or added axioms. Lean remains uncompiled.")


if __name__ == "__main__":
    main()
