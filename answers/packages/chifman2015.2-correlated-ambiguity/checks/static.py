#!/usr/bin/env python3
"""Source-only checks. This does not invoke Lean or certify elaboration."""
import argparse
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
parser = argparse.ArgumentParser()
parser.add_argument("--schema", type=Path)
args = parser.parse_args()
subprocess.run([sys.executable, str(ROOT/"lean/scripts/sync.py"), "--check"], check=True)
lean_files = sorted(f for f in (ROOT/"lean").rglob("*.lean") if ".lake" not in f.parts)
for file in lean_files:
    if file.name == "Challenge.lean":
        continue
    source = re.sub(r"/-[\s\S]*?-/", "", file.read_text())
    source = re.sub(r"--[^\n]*", "", source)
    forbidden = re.findall(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b", source)
    if forbidden:
        raise SystemExit(f"Forbidden proof-source token in {file}: {forbidden}")
challenge = (ROOT/"lean/palomar/Ambiguity/Challenge.lean").read_text()
config = json.loads((ROOT/"lean/palomar/Ambiguity/comparator.json").read_text())
assert len(config["theorem_names"]) == 17
assert len(re.findall(r"^  sorry$", challenge, re.M)) == 17
manifest = json.loads((ROOT/"lean/lake-manifest.json").read_text())
assert manifest["name"] == "Ambiguity"
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
schema_status = "not requested"
if args.schema:
    import yaml
    import jsonschema
    jsonschema.validate(yaml.safe_load((ROOT/"lean/palomar/Ambiguity/formalization.yaml").read_text()),
                        json.loads(args.schema.read_text()))
    schema_status = "passed official v0.4 schema"
report = {
    "status": "passed",
    "targets": 17,
    "schema": schema_status,
    "library_and_solution_proof_holes": 0,
    "intentional_challenge_holes": 17,
    "lean_compilation": "recorded separately in checks/build-repair-verification.json",
    "kernel_and_axiom_audit": "recorded separately in checks/build-repair-verification.json",
    "comparator_and_nanoda": "con-ron/NanoDa/Lean verdicts recorded separately; this script checks sources",
    "source_sha256": {str(f.relative_to(ROOT)): hashlib.sha256(f.read_bytes()).hexdigest()
                      for f in lean_files},
}
(ROOT/"checks/static-results.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k != "source_sha256"}, indent=2))
