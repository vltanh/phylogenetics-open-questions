#!/usr/bin/env python3
"""Static checks only. This script never invokes Lean or claims elaboration."""
from pathlib import Path
import importlib.util
import json
import re
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
script = ROOT / "lean/scripts/sync_submission.py"
spec = importlib.util.spec_from_file_location("sync_submission", script)
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)
for path, expected in sync.render().items():
    assert path.read_text() == expected, f"stale generated file: {path}"
paths = list((ROOT / "lean/NormalizedSP").glob("*.lean"))
paths += [ROOT / "lean/palomar/NormalizedSP/Solution.lean"]
for path in paths:
    text = path.read_text()
    assert not re.search(r"\b(sorry|admit|native_decide)\b", text), path
    assert not re.search(r"^\s*(axiom|unsafe|opaque)\b", text, re.M), path
metadata = yaml.safe_load((ROOT / "lean/palomar/NormalizedSP/formalization.yaml").read_text())
schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
jsonschema.validate(metadata, schema)
manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
assert manifest["name"] == "NormalizedSP"
assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
challenge = (ROOT / "lean/palomar/NormalizedSP/Challenge.lean").read_text()
assert len(re.findall(r"\bsorry\b", challenge)) == len(sync.TARGETS)
result = {"targets": len(sync.TARGETS), "definition_signature_replay_sync": True,
          "proof_source_admission_scan": True, "metadata_v0_4": True,
          "pinned_dependencies": True, "lean_compilation": "not run by this static checker"}
print(json.dumps(result, indent=2))
(ROOT / "checks/package_checks.json").write_text(json.dumps(result, indent=2) + "\n")
