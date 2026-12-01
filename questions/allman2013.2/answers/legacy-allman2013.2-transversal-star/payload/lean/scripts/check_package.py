#!/usr/bin/env python3
"""Static package checks only. Does not compile or claim to verify Lean."""

import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "TransversalSTAR"


def strip_comments(text):
    # Lean block comments nest. Strings in this package contain no comment delimiters.
    result = []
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
            i = text.find("\n", i)
            if i < 0:
                break
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, "Unclosed block comment"
    return "".join(result)


def statements(text):
    clean = strip_comments(text)
    pattern = r"(?m)^theorem\s+(\w+)\s*([\s\S]*?)\s*:=\s*by\b"
    return {m.group(1): " ".join(m.group(2).split()) for m in re.finditer(pattern, clean)}


def main():
    challenge = (PALOMAR / "Challenge.lean").read_text()
    solution = (PALOMAR / "Solution.lean").read_text()
    imports = re.findall(r"(?m)^import\s+(.+)$", challenge)
    assert imports == ["TransversalSTAR.Defs"], imports
    definitions = strip_comments((ROOT / "TransversalSTAR" / "Defs.lean").read_text())
    assert not re.search(r"\b(theorem|lemma|axiom|sorry|admit)\b", definitions)
    cs, ss = statements(challenge), statements(solution)
    assert cs == ss, "Challenge and Solution signatures differ"
    config = json.loads((PALOMAR / "comparator.json").read_text())
    assert set(config["theorem_names"]) == {f"TransversalSTARChallenge.{s}" for s in cs}
    assert len(cs) == 8
    files = list((ROOT / "TransversalSTAR").glob("*.lean")) + [PALOMAR / "Solution.lean"]
    for path in files:
        clean = strip_comments(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", clean), str(path)
    assert len(re.findall(r"\bsorry\b", strip_comments(challenge))) == 8
    print(f"Static package checks passed: {len(cs)} exact text signatures, theorem-free definitions,")
    print(f"{len(files)} proof/model files without admitted proofs; no compilation performed.")


if __name__ == "__main__":
    main()
