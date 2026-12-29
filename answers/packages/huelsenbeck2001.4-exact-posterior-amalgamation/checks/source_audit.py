#!/usr/bin/env python3
"""Check original theorem interfaces, proof sources, pins and registry metadata."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
PAL = LEAN / "palomar/PosteriorAmalgamation"


def signatures(text):
    text = re.sub(r"/\-.*?\-/", "", text, flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    result = {}
    pattern = r"(?m)^(?:(private) )?(?:@\[[^\n]*\] )?theorem ([\w.]+)"
    for match in re.finditer(pattern, text):
        depth, index = 0, match.end()
        while index < len(text):
            if text[index:index + 2] == ":=" and depth == 0:
                value = " ".join(text[match.end():index].split())
                value = re.sub(r"(?<![\w.])Tree\b", "PosteriorAmalgamation.Tree", value)
                result[match.group(2)] = {"private": bool(match.group(1)), "signature": value}
                break
            if text[index] in "([{":
                depth += 1
            elif text[index] in ")]}":
                depth -= 1
            index += 1
        else:
            raise AssertionError("Missing theorem body: " + match.group(2))
    return result


subprocess.run([sys.executable, str(LEAN / "scripts/sync_submission.py"), "--check"], check=True)
fidelity = json.loads((ROOT / "checks/target-fidelity.json").read_text())
assert fidelity["original_public_theorem_headers_preserved"] == 42
for entry in fidelity["original_files"]:
    path = ROOT / entry["file"]
    assert hashlib.sha256(path.read_bytes()).hexdigest() == entry["sha256"], path
    assert signatures(path.read_text()) == entry["theorem_headers"], path
challenge = (PAL / "Challenge.lean").read_text()
solution = (PAL / "Solution.lean").read_text()
assert signatures(challenge) == signatures(solution)
config = json.loads((PAL / "comparator.json").read_text())
assert set(config["theorem_names"]) == {
    "PosteriorAmalgamationChallenge." + name for name in signatures(challenge)
}
assert len(config["theorem_names"]) == 14
assert config["enable_nanoda"] is True
assert set(config["permitted_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
for path in [*(LEAN / "PosteriorAmalgamation").glob("*.lean"), PAL / "Solution.lean"]:
    text = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|opaque)\b", text), path
assert len(re.findall(r"\bsorry\b", challenge)) == 14
metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
assert set(metadata["status"]["axioms"]) == set(config["permitted_axioms"])
assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
manifest = json.loads((LEAN / "lake-manifest.json").read_text())
assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
print("PASS: 42 original public headers, 14 original targets, exact source hashes, copied definitions, admission scan, pins and v0.4 schema")
