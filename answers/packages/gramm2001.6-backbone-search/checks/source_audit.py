#!/usr/bin/env python3
"""Enforce original target/model fidelity, proof hygiene, pins and metadata."""
from pathlib import Path
import hashlib
import json
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/BackboneSearch"


def uncomment(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))


def headers(text):
    text = uncomment(text)
    result = {name: " ".join(header.split()) for name, header in
              re.findall(r"(?ms)^theorem ([\w.]+)(.*?)(?=:=\s*(?:by\b|lt_of_lt_of_le\b))", text)}
    assert len(result) == len(re.findall(r"(?m)^theorem ", text))
    assert all("theorem " not in header for header in result.values())
    return result


def normalize(header):
    return "".join(header.replace("«over»", "over").split())


fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
assert fidelity["original_public_theorem_headers_preserved"] == 10
assert fidelity["submission_target_headers_preserved"] == 10
for entry in fidelity["original_files"]:
    path = ROOT / entry["file"]
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"], path
    assert headers(path.read_text()) == entry["theorem_headers"], path
    assert {k: normalize(v) for k, v in entry["theorem_headers"].items()} == {
        k: normalize(v) for k, v in entry["original_theorem_headers"].items()}, path
    if entry["byte_identical_to_original"]:
        assert entry["sha256"] == entry["original_sha256"]
defs = (LEAN / "BackboneSearch/Defs.lean").read_text()
challenge = (PAL / "Challenge.lean").read_text()
solution = (PAL / "Solution.lean").read_text()
results = (LEAN / "BackboneSearch/Results.lean").read_text()
assert headers(results) == headers(challenge) == headers(solution)
shared = lambda text: text.split("namespace BackboneSearch\n", 1)[1].split("\nend BackboneSearch", 1)[0]
assert shared(defs) == shared(challenge)
assert len(re.findall(r"(?m)^def ", shared(defs))) == 25
assert re.findall(r"^public import (.+)$", challenge, re.M) == ["Mathlib"]
assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == 10
for path in [*(LEAN / "BackboneSearch").glob("*.lean"), PAL / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b",
                         uncomment(path.read_text())), path
config = json.loads((PAL / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"BackboneSearchChallenge." + name for name in headers(results)}
assert len(config["theorem_names"]) == 10 and config["enable_nanoda"] is True
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert metadata["status"]["sorry_count"] == 0
assert set(metadata["status"]["axioms"]) == set(config["permitted_axioms"])
assert {x["lean"] for x in metadata["alignment"]["statements"]} == set(config["theorem_names"])
assert all(x["status"] == "proved" for x in metadata["alignment"]["statements"])
assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
manifest = json.loads((LEAN / "lake-manifest.json").read_text())
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
print("PASS: all 10 original targets, 25 independent copied definitions, fixed source hashes, proof hygiene, pins and v0.4 schema")
