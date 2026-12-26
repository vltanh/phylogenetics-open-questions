#!/usr/bin/env python3
"""Static alignment and metadata audit. Does not elaborate or kernel-check Lean."""
from pathlib import Path
import re, json
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]


def statements(text):
    return {name: sig.strip() for name, sig in
            re.findall(r"theorem\s+(\w+)([\s\S]*?)\s*:= by", text)}


def main():
    main = (ROOT / "lean/TropicalLineSearch/Main.lean").read_text()
    defs = (ROOT / "lean/TropicalLineSearch/Defs.lean").read_text()
    challenge = (ROOT / "lean/palomar/TropicalLineSearch/Challenge.lean").read_text()
    solution = (ROOT / "lean/palomar/TropicalLineSearch/Solution.lean").read_text()
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    signatures = statements(main)
    assert list(signatures) == targets
    assert signatures == statements(challenge) == statements(solution)
    body = defs.split("namespace TropicalLineSearch\n", 1)[1].rsplit("end TropicalLineSearch", 1)[0]
    assert body in challenge and body in solution
    assert challenge.startswith("import Mathlib\n")
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    for label, text in (("Main", main), ("Defs", defs), ("Solution", solution)):
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), label
    comparator = json.loads((ROOT / "lean/palomar/TropicalLineSearch/comparator.json").read_text())
    assert comparator["theorem_names"] == ["TropicalLineSearchChallenge." + n for n in targets]
    metadata = yaml.safe_load((ROOT / "lean/palomar/TropicalLineSearch/formalization.yaml").read_text())
    schema = json.loads((ROOT / "checks/formalization.schema.json").read_text())
    jsonschema.validate(metadata, schema)
    entries = metadata["alignment"]["statements"]
    assert sorted(entry["lean"] for entry in entries) == sorted(comparator["theorem_names"])
    assert all(entry["status"] == "verified" for entry in entries)
    print({"matching_targets": len(targets), "independent_definitions": True,
           "source_holes_outside_challenge": 0, "metadata_schema": "v0.4"})


if __name__ == "__main__":
    main()
