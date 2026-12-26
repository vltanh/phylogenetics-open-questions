#!/usr/bin/env python3
"""Static source audit only. Does not compile Lean or replace Comparator."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
BEGIN = "-- BEGIN SHARED DEFINITIONS"
END = "-- END SHARED DEFINITIONS"


def shared(text):
    assert text.count(BEGIN) == text.count(END) == 1
    return text[text.index(BEGIN):text.index(END) + len(END)]


def header(text, name):
    result = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*?(?= := by\n)", text, re.M)
    assert result, name
    return result.group(0)


def main():
    definitions = (ROOT / "ConditionalKR/Defs.lean").read_text()
    development = (ROOT / "ConditionalKR/Main.lean").read_text()
    challenge = (ROOT / "palomar/ConditionalKR/Challenge.lean").read_text()
    solution = (ROOT / "palomar/ConditionalKR/Solution.lean").read_text()
    assert shared(definitions) == shared(challenge), "Challenge definitions changed"
    entries = json.loads((ROOT / "scripts/statements.json").read_text())
    for entry in entries:
        name = entry["name"]
        assert header(development, name) == header(challenge, name) == header(solution, name), name
        assert "exact ConditionalKR." + name + " " in solution
    for text in (definitions, development, solution):
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text)
    assert len(re.findall(r"\bsorry\b", challenge)) == len(entries)
    config = json.loads((ROOT / "palomar/ConditionalKR/comparator.json").read_text())
    assert config["theorem_names"] == ["ConditionalKRChallenge." + e["name"] for e in entries]
    assert config["challenge_module"] == "ConditionalKR.Challenge"
    assert config["solution_module"] == "ConditionalKR.Solution"
    print(f"PASS: {len(entries)} theorem headers and shared definitions agree exactly.")
    print("PASS: no proof placeholders or added axioms in development/Solution.")
    print("STATUS: source-reviewed, uncompiled; kernel/comparator verification pending.")


if __name__ == "__main__":
    main()
