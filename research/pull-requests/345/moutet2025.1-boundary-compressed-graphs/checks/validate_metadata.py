#!/usr/bin/env python3
"""Validate metadata against the bundled official v0.4 schema.

Upstream:
https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/formalization.schema.json
Metadata validation is independent of proof validity.
"""
from pathlib import Path
import json
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
schema = json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text())
metadata = json.loads((ROOT / "lean/palomar/BoundaryCompression/formalization.yaml").read_text())
jsonschema.Draft202012Validator(schema).validate(metadata)
assert metadata["version"] == "v0.4"
assert len(metadata["alignment"]["statements"]) == 16
print("Official v0.4 schema passed; 16 source-reviewed uncompiled draft targets.")
