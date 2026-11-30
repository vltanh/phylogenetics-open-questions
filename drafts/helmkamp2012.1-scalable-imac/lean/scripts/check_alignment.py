#!/usr/bin/env python3
"""Textual source alignment, not Lean elaboration or proof checking."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent
BEGIN, END = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS\n"


def shared(text):
    assert text.count(BEGIN) == 1 and text.count(END) == 1
    return text.split(BEGIN)[1].split(END)[0]


def headers(text):
    return {m.group(1): m.group(0)[:-len(" := by")]
            for m in re.finditer(r"(?m)^theorem (\w+)\b([\s\S]*?) := by", text)}


def main():
    challenge = (ROOT / "palomar/IMAC/Challenge.lean").read_text()
    solution = (ROOT / "palomar/IMAC/Solution.lean").read_text()
    assert shared(challenge) == shared((ROOT / "IMAC/Defs.lean").read_text())
    assert re.findall(r"(?m)^public import (.+)$", challenge) == ["Mathlib"]
    c, s = headers(challenge), headers(solution)
    assert c == s
    library = {}
    for path in (ROOT / "IMAC").glob("*.lean"):
        text = path.read_text()
        assert not re.search(r"\b(sorry|admit|axiom)\b", text), path
        library.update(headers(text))
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    assert all(library.get(name) == header for name, header in c.items())
    config = json.loads((ROOT / "palomar/IMAC/comparator.json").read_text())
    assert set(config["theorem_names"]) == {"IMACChallenge." + name for name in c}
    assert len(c) == 25
    print(f"PASS: {len(c)} exact theorem headers; standalone copied definitions; no library/Solution proof holes.")
    print("This check does not compile or verify Lean proof terms.")


if __name__ == "__main__":
    main()
