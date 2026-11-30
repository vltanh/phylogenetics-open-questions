#!/usr/bin/env python3
"""Validate source interfaces and official metadata without compiling Lean."""
from pathlib import Path
import json
import subprocess
import sys
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_submission.py"), "--check"], check=True)
schema = json.loads((ROOT / "formalization.v0.4.schema.json").read_text())
metadata = yaml.safe_load((ROOT / "lean/palomar/MinimumSpread/formalization.yaml").read_text())
jsonschema.validate(metadata, schema)
config = json.loads((ROOT / "lean/palomar/MinimumSpread/comparator.json").read_text())
assert len(config["theorem_names"]) == 38
assert len(set(config["theorem_names"])) == 38
assert metadata["status"]["sorry_count"] == 0
assert "uncompiled" in metadata["status"]["scope"]
print(json.dumps({"status": "passed", "metadata_schema": "official v0.4",
                  "targets": 38, "lean_compiled": False}, indent=2))
