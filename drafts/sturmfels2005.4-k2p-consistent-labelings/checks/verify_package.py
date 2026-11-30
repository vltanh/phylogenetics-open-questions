#!/usr/bin/env python3
"""Static package checks. This script does not run Lean or certify a proof."""

import argparse
import json
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/K2PLabelings"
BEGIN = "-- BEGIN SHARED DEFINITIONS\n"
END = "-- END SHARED DEFINITIONS\n"


def shared(text):
    assert text.count(BEGIN) == text.count(END) == 1
    return text[text.index(BEGIN):text.index(END) + len(END)]


def theorem_head(text, name):
    matches = re.findall(r"(?m)^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text)
    assert len(matches) == 1, (name, len(matches))
    return matches[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--schema", type=Path, help="official formalization.yaml v0.4 JSON schema")
    args = parser.parse_args()
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    defs = (LEAN / "K2PLabelings/Defs.lean").read_text()
    assert shared(challenge) == shared(defs)
    assert re.findall(r"(?m)^import .*$", challenge) == ["import Mathlib"]
    assert "import K2PLabelings.Challenge" not in solution
    config = json.loads((PAL / "comparator.json").read_text())
    names = [n.split(".")[-1] for n in config["theorem_names"]]
    assert len(names) == len(set(names)) == 13
    library = "\n".join(p.read_text() for p in (LEAN / "K2PLabelings").glob("*.lean"))
    for name in names:
        assert theorem_head(challenge, name) == theorem_head(solution, name)
        assert theorem_head(challenge, name) == theorem_head(library, name)
    forbidden = re.compile(r"\b(sorry|admit|axiom|native_decide)\b")
    for p in (LEAN / "K2PLabelings").glob("*.lean"):
        assert not forbidden.search(p.read_text()), p
    assert not forbidden.search(solution)
    assert len(re.findall(r"\bsorry\b", challenge)) == 13
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", shared(challenge))
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    if args.schema:
        import yaml
        import jsonschema
        jsonschema.validate(yaml.safe_load((PAL / "formalization.yaml").read_text()),
                            json.loads(args.schema.read_text()))
        print("PASS: metadata matches supplied v0.4 schema.")
    print("PASS: 13 Challenge/Solution/library statement headers agree.")
    print("PASS: standalone Challenge has identical canonical shared definitions.")
    print("PASS: library/Solution contain no admissions, added axioms or native_decide.")
    print("PASS: toolchain and Mathlib revision pins agree with the reference package.")
    print("Lean compilation, kernel checks, axiom audit, Comparator and NanoDa NOT RUN.")


if __name__ == "__main__":
    main()
