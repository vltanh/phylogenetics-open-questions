#!/usr/bin/env python3
"""Validate the submission metadata against the bundled official v0.4 schema.

Requires PyYAML and jsonschema. This does not invoke Lean or Palomar.
Schema source:
https://raw.githubusercontent.com/mathlib-initiative/formalization.yaml/main/schema/v0.4.schema.json
"""
from pathlib import Path
import json
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
schema = json.loads((ROOT / 'checks/formalization.schema.json').read_text())
metadata = yaml.safe_load((ROOT / 'lean/palomar/CompressedDCT/formalization.yaml').read_text())
jsonschema.Draft7Validator(schema).validate(metadata)
print('formalization.yaml conforms to the bundled official v0.4 schema')
