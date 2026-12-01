#!/usr/bin/env python3
"""Validate against the official v0.4 schema vendored verbatim for reproducibility."""
from pathlib import Path
import json
import jsonschema
import yaml

root = Path(__file__).resolve().parents[1]
metadata = yaml.safe_load((root / "lean/palomar/TailRate/formalization.yaml").read_text())
schema = json.loads((root / "checks/formalization-v0.4.schema.json").read_text())
jsonschema.validate(metadata, schema)
print("Palomar formalization.yaml validates against the official v0.4 JSON schema.")
