#!/usr/bin/env python3
"""Text-only definition/signature and proof-hole checks; never a Lean build."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "palomar/StiefelContainment"


def block(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("\n-- END SHARED DEFINITIONS", 1)[0]


def headers(text):
    return {m.group(1): " ".join(m.group(0).split())
            for m in re.finditer(r"(?ms)^theorem\s+(\w+)\b.*?\s*:=\s*by", text)}


def code_only(text):
    # These files have no nested block comments; strip comments before scanning.
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))


def main():
    challenge = (PACKAGE / "Challenge.lean").read_text()
    solution = (PACKAGE / "Solution.lean").read_text()
    defs = (ROOT / "StiefelContainment/Defs.lean").read_text()
    defs = defs.split("namespace StiefelContainment\n", 1)[1].rsplit("\nend StiefelContainment", 1)[0].strip()
    assert block(challenge) == block(solution) == defs, "Definition copies differ"
    ch, so = headers(challenge), headers(solution)
    config = json.loads((PACKAGE / "comparator.json").read_text())
    names = [n.split(".")[-1] for n in config["theorem_names"]]
    assert set(ch) == set(so) == set(names), "Challenge targets differ from configuration"
    for name in names:
        assert ch[name] == so[name], f"Signature mismatch: {name}"
    libraries = list((ROOT / "StiefelContainment").glob("*.lean"))
    for path in libraries + [PACKAGE / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code_only(path.read_text())), path
    challenge_holes = len(re.findall(r"\bsorry\b", code_only(challenge)))
    assert challenge_holes == len(names)
    print(f"PASS: identical independent definitions; {len(names)} exact Challenge/Solution signatures")
    print(f"PASS: {len(libraries)} proof modules and Solution contain no holes or extra axiom declarations")
    print("This is a source-level check. Lean compilation and the Palomar comparator were not run.")


if __name__ == "__main__":
    main()
