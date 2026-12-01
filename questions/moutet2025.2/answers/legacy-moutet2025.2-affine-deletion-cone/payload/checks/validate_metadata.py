#!/usr/bin/env python3
"""Validate the submission metadata using the official vendored v0.4 schema."""
from pathlib import Path
import json
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
schema = json.loads((root / "checks/formalization-v0.4.schema.json").read_text())
metadata = yaml.safe_load((root / "lean/palomar/AffineDeletion/formalization.yaml").read_text())
jsonschema.validate(metadata, schema)
print(json.dumps({"metadata_schema": "v0.4", "status": "passed", "lean_compiled": False}))
