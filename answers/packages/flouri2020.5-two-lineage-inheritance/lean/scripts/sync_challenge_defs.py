#!/usr/bin/env python3
"""Verify the theorem-free model boundary and exact public statement alignment.

The definitions are shared, so no copied definition block needs rewriting.
--check is accepted for the repository's standard validation protocol.
"""

import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def signature(text, name):
    start = text.index("theorem " + name)
    end = text.index(":=", start)
    return " ".join(text[start:end].split())


def main():
    if any(arg != "--check" for arg in sys.argv[1:]):
        raise SystemExit("Usage: sync_challenge_defs.py [--check]")
    definitions = {"InheritanceMoments.Defs", "InheritanceMoments.ExtendedDefs"}
    for module in definitions:
        path = ROOT / (module.replace(".", "/") + ".lean")
        text = without_comments(path.read_text())
        assert not re.search(r"\b(theorem|lemma|axiom|sorry)\b", text), path
        imports = re.findall(r"^import (InheritanceMoments\.[\w.]+)$", text, re.M)
        assert set(imports).issubset(definitions), (path, imports)
    challenge = (ROOT / "palomar/InheritanceMoments/Challenge.lean").read_text()
    solution = (ROOT / "palomar/InheritanceMoments/Solution.lean").read_text()
    imports = re.findall(r"^import (InheritanceMoments\.[\w.]+)$", challenge, re.M)
    assert imports == ["InheritanceMoments.ExtendedDefs"]
    assert "import InheritanceMoments.Challenge" not in solution
    records = json.loads((ROOT / "scripts/statement_manifest.json").read_text())
    for row in records:
        name = row["name"]
        lib = (ROOT / ("InheritanceMoments/" + row["module"] + ".lean")).read_text()
        expected = signature(lib, name)
        assert signature(challenge, name) == expected, ("challenge", name)
        assert signature(solution, name) == expected, ("solution", name)
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(records)
    for path in list((ROOT / "InheritanceMoments").glob("*.lean")) + [
            ROOT / "palomar/InheritanceMoments/Solution.lean"]:
        assert not re.search(r"\b(sorry|axiom)\b", without_comments(path.read_text())), path
    config = json.loads((ROOT / "palomar/InheritanceMoments/comparator.json").read_text())
    assert config["theorem_names"] == ["InheritanceMomentsChallenge." + r["name"] for r in records]
    print(f"PASS: theorem-free shared definitions; {len(records)} identical public signatures;")
    print("no new axioms or proof placeholders in library/Solution.")


if __name__ == "__main__":
    main()
