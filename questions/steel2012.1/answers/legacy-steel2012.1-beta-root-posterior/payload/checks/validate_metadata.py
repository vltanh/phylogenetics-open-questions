#!/usr/bin/env python3
"""Validate the bundled Palomar metadata without network or Lean calls."""
from pathlib import Path
import hashlib, json
import jsonschema
import yaml
ROOT = Path(__file__).resolve().parents[1]
p = ROOT / 'lean/palomar/BetaRooting'
schema_path = ROOT / 'checks/schema/v0.4.schema.json'
schema = json.loads(schema_path.read_text())
metadata = yaml.safe_load((p / 'formalization.yaml').read_text())
jsonschema.Draft7Validator.check_schema(schema)
jsonschema.Draft7Validator(schema).validate(metadata)
config = json.loads((p / 'comparator.json').read_text())
assert {x['lean'] for x in metadata['alignment']['statements']} == set(config['theorem_names'])
assert {x['declaration'] for x in metadata['status']['main_results']} == set(config['theorem_names'])
assert all(x['status'] == 'source-reviewed uncompiled draft' for x in metadata['alignment']['statements'])
assert metadata['status']['sorry_count'] == 0
print(json.dumps({'metadata_validation':'PASS','schema':'v0.4','schema_sha256':hashlib.sha256(schema_path.read_bytes()).hexdigest(),'aligned_targets':len(config['theorem_names']),'lean_compilation':'NOT RUN'}))
