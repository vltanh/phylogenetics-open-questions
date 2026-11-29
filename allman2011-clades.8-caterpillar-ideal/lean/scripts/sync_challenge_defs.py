#!/usr/bin/env python3
"""Check the shared definition-only contract and independent challenge statements.

The historical script name is retained for the documented CI command. No source
copying is needed: Challenge and Solution use the same elaborated definitions.
"""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    # The checked files use non-nested block comments.
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))


def imports(text):
    return re.findall(r"^(?:public\s+)?import\s+(\S+)", text, flags=re.M)


def statements(text):
    return {
        name: " ".join(statement.split())
        for name, statement in re.findall(
            r"^theorem\s+(\w+)\s*(.*?)\s*:=\s*by\b", text, flags=re.M | re.S
        )
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true", help="check the definition contract")
    parser.parse_args()
    definitions = [without_comments((ROOT / f"CladeIdeal/{name}.lean").read_text())
                   for name in ("Defs", "PseudoDefs")]
    challenge = without_comments((ROOT / "palomar/CladeIdeal/Challenge.lean").read_text())
    solution = without_comments((ROOT / "palomar/CladeIdeal/Solution.lean").read_text())
    for definition in definitions:
        assert imports(definition) and all(name.startswith("Mathlib.") for name in imports(definition))
        assert not re.search(r"\b(theorem|lemma|axiom|opaque|sorry|admit)\b", definition)
    assert imports(challenge) == ["CladeIdeal.Defs", "CladeIdeal.PseudoDefs"]
    assert statements(challenge) == statements(solution)
    config = json.loads((ROOT / "palomar/CladeIdeal/comparator.json").read_text())
    expected = {name.removeprefix("CladeIdealChallenge.") for name in config["theorem_names"]}
    assert set(statements(challenge)) == expected
    assert len(re.findall(r"\bsorry\b", challenge)) == len(expected)
    assert not re.search(r"\b(sorry|admit|axiom)\b", solution)
    print("PASS: shared definition-only contract; independent challenge; identical theorem statements")


if __name__ == "__main__":
    main()
