#!/usr/bin/env python3
"""Validate original interfaces, independent definitions, pins and v0.4 metadata."""
from pathlib import Path
import hashlib
import json
import re

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/Hybrid"


def uncomment(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", text, flags=re.S))


def headers(text):
    text = uncomment(text)
    result = {}
    for match in re.finditer(r"(?m)^theorem ([\w.]+)", text):
        depth, index = 0, match.end()
        while index < len(text):
            if text[index:index + 2] == ":=" and depth == 0:
                result[match.group(1)] = " ".join(text[match.end():index].split())
                break
            if text[index] in "([{":
                depth += 1
            elif text[index] in ")]}":
                depth -= 1
            index += 1
        else:
            raise AssertionError("Missing theorem body: " + match.group(1))
    return result


fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
assert fidelity["original_public_theorem_headers_preserved"] == 22
assert fidelity["submission_target_headers_preserved"] == 22
for entry in fidelity["original_files"]:
    path = ROOT / entry["file"]
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"], path
    assert headers(path.read_text()) == entry["theorem_headers"], path
defs = (LEAN / "Hybrid/Defs.lean").read_text()
challenge = (PAL / "Challenge.lean").read_text()
solution = (PAL / "Solution.lean").read_text()
main = (LEAN / "Hybrid/Main.lean").read_text()
assert headers(main) == headers(challenge) == headers(solution)
shared = lambda text: text.split("namespace Hybrid\n", 1)[1].split("\nend Hybrid", 1)[0]
assert shared(defs) == shared(challenge)
assert len(re.findall(r"(?m)^def ", shared(defs))) == 21
assert re.findall(r"^public import (.+)$", challenge, re.M) == ["Mathlib"]
assert len(re.findall(r"\bsorry\b", uncomment(challenge))) == 22
for path in [*(LEAN / "Hybrid").glob("*.lean"), PAL / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b", uncomment(path.read_text())), path
config = json.loads((PAL / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"HybridChallenge." + name for name in headers(main)}
assert len(config["theorem_names"]) == 22 and config["enable_nanoda"] is True
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert set(metadata["status"]["axioms"]) == set(config["permitted_axioms"])
assert {x["lean"] for x in metadata["alignment"]["statements"]} == set(config["theorem_names"])
assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
manifest = json.loads((LEAN / "lake-manifest.json").read_text())
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
print("PASS: 22 original targets, 21 independent copied definitions, fixed source hashes, admissions, pins and v0.4 schema")
