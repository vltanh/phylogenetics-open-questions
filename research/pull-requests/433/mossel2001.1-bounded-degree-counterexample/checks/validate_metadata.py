#!/usr/bin/env python3
"""Validate the registry metadata against the vendored official v0.4 schema."""
from pathlib import Path
import hashlib
import json
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
SCHEMA = ROOT / "checks/formalization-v0.4.schema.json"
METADATA = ROOT / "lean/palomar/BurstPipes/formalization.yaml"

schema = json.loads(SCHEMA.read_text())
data = yaml.safe_load(METADATA.read_text())
errors = sorted(jsonschema.Draft7Validator(schema).iter_errors(data),
                key=lambda error: str(list(error.path)))
result = {
    "result": "PASS" if not errors else "FAIL",
    "metadata": str(METADATA.relative_to(ROOT)),
    "schema_version": "v0.4",
    "schema_source": "https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json",
    "schema_git_blob": "19f4a46a1bc0e4798dca7bcb7ed57281b1c8c996",
    "schema_sha256": hashlib.sha256(SCHEMA.read_bytes()).hexdigest(),
    "errors": [{"path": list(error.path), "message": error.message} for error in errors],
    "compilation_or_comparator_performed": False,
}
print(json.dumps(result, indent=2))
raise SystemExit(bool(errors))
