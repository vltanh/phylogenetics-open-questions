#!/usr/bin/env python3
"""Source/packaging checks only; this script never invokes Lean."""
from pathlib import Path
import argparse
import json
import re

parser = argparse.ArgumentParser()
parser.add_argument("--schema", type=Path, help="optional formalization.yaml v0.4 JSON schema")
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
palomar = root / "palomar/MarkerAggregation"
defs = (root / "MarkerAggregation/Defs.lean").read_text()
challenge = (palomar / "Challenge.lean").read_text()
solution = (palomar / "Solution.lean").read_text()
config = json.loads((palomar / "comparator.json").read_text())


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]


def signatures(text):
    entries = re.findall(r"(?m)^theorem\s+(\w+)\b([\s\S]*?) := by", text)
    assert len({n for n, _ in entries}) == len(entries), "duplicate theorem names"
    return {n: " ".join(s.split()) for n, s in entries}


assert shared(defs) == shared(challenge), "Challenge definitions differ"
cs, ss = signatures(challenge), signatures(solution)
assert cs == ss, "Challenge/Solution theorem signatures differ"
assert set(config["theorem_names"]) == {"MarkerAggregationChallenge." + n for n in cs}
assert len(cs) == 12
assert "import MarkerAggregation" not in challenge
assert re.findall(r"(?m)^public import (.*)$", challenge) == ["Mathlib"]
library_signatures = {}
for path in (root / "MarkerAggregation").glob("*.lean"):
    text = path.read_text()
    library_signatures.update(signatures(text))
    uncommented = re.sub(r"/\-[\s\S]*?\-/", "", text)
    uncommented = re.sub(r"--[^\n]*", "", uncommented)
    assert not re.search(r"\b(sorry|admit|sorryAx)\b|(?m:^\s*axiom\s)", uncommented), path
for name, signature in ss.items():
    assert library_signatures[name] == signature, name
assert not re.search(r"\b(sorry|admit|sorryAx)\b|(?m:^\s*axiom\s)", solution)
assert challenge.count("\n  sorry\n") == len(cs)
manifest = json.loads((root / "lake-manifest.json").read_text())
assert manifest["name"] == "MarkerAggregation"
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert (root / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
if args.schema:
    import yaml
    import jsonschema
    metadata = yaml.safe_load((palomar / "formalization.yaml").read_text())
    jsonschema.validate(metadata, json.loads(args.schema.read_text()))
    assert len(metadata["alignment"]["statements"]) == len(cs)
print("PASS: 12 independent targets; definitions/signatures/pins align; no library or Solution holes")
print("NOT RUN: Lean elaboration, kernel checking, enforcing axiom audit, Palomar Comparator")
