#!/usr/bin/env python3
"""Textual checks only; this does not elaborate or kernel-check Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
BEGIN, END = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"


def shared(text):
    assert text.count(BEGIN) == text.count(END) == 1
    return text.split(BEGIN)[1].split(END)[0]


def headers(text):
    return {m.group(1): m.group(0)[:-len(" := by")]
            for m in re.finditer(r"(?m)^theorem (\w+)\b([\s\S]*?) := by", text)}


def main():
    challenge = (ROOT / "palomar/NNICorrection/Challenge.lean").read_text()
    solution = (ROOT / "palomar/NNICorrection/Solution.lean").read_text()
    assert shared(challenge) == shared((ROOT / "NNICorrection/Defs.lean").read_text())
    assert re.findall(r"(?m)^public import (.+)$", challenge) == ["Mathlib"]
    c, s = headers(challenge), headers(solution)
    assert c == s
    library = {}
    for path in (ROOT / "NNICorrection").glob("*.lean"):
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), path
        library.update(headers(text))
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    assert all(library.get(name) == header for name, header in c.items())
    config = json.loads((ROOT / "palomar/NNICorrection/comparator.json").read_text())
    assert set(config["theorem_names"]) == {"NNICorrectionChallenge." + n for n in c}
    assert len(c) == 11
    assert len(re.findall(r"\bsorry\b", challenge)) == len(c)
    print(f"PASS: {len(c)} exact headers; standalone canonical definitions; no library/Solution holes.")
    print("Source alignment only: no Lean compiler or kernel verifier was run.")


if __name__ == "__main__":
    main()
