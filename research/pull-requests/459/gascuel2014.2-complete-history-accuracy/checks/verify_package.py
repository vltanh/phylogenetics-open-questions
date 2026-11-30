#!/usr/bin/env python3
"""Validate official v0.4 metadata and source-level package correspondence.

Requires jsonschema. No Lean process, elaborator, kernel, Comparator or NanoDa
is invoked. Official schema upstream:
https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
"""
from pathlib import Path
import importlib.util
import json
import jsonschema
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
metadata = json.loads((ROOT / "lean/palomar/CompleteHistory/formalization.yaml").read_text())
jsonschema.Draft202012Validator(schema).validate(metadata)
spec = importlib.util.spec_from_file_location("targets", ROOT / "lean/scripts/sync_targets.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
expected = ["CompleteHistoryChallenge." + item[1] for item in module.TARGETS]
assert [x["lean"] for x in metadata["alignment"]["statements"]] == expected
comparator = json.loads((ROOT / "lean/palomar/CompleteHistory/comparator.json").read_text())
assert comparator["theorem_names"] == expected
assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
assert metadata["status"]["sorry_count"] == 0
assert metadata["status"]["sorry_in_definitions"] == 0
for row in metadata["status"]["main_results"]:
    assert row["declaration"] in expected
    assert (ROOT / "lean" / row["file"]).is_file()
    assert (ROOT / "lean" / row["comparator_config"]).is_file()
assert (ROOT / "docs/paper.pdf").read_bytes().startswith(b"%PDF-")
assert (ROOT / "docs/INDEPENDENT_REVIEW.md").is_file()
assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
assert next(x for x in manifest["packages"] if x["name"] == "mathlib")["rev"] == \
    "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_targets.py"), "--check"], check=True)
print(json.dumps({"official_schema": "v0.4 passed", "synchronized_targets": len(expected),
                  "pinned_dependencies": "passed", "lean_compiled": False,
                  "kernel_comparator_nanoda_run": False}, indent=2))
