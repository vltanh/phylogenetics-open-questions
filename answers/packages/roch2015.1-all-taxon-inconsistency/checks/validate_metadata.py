#!/usr/bin/env python3
"""Validate submission metadata against a supplied official v0.4 JSON schema.

Usage: python checks/validate_metadata.py /path/to/v0.4.schema.json
Requires PyYAML and jsonschema. The schema is an external format specification;
this script records its hash so the performed validation is reproducible.
"""
from pathlib import Path
import argparse
import hashlib
import json
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("schema", type=Path)
    args = parser.parse_args()
    schema_bytes = args.schema.read_bytes()
    schema = json.loads(schema_bytes)
    metadata = yaml.safe_load((ROOT / "lean/palomar/ConcatenationNNI/formalization.yaml").read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.Draft7Validator(schema).validate(metadata)
    report = dict(status="passed", schema_id=schema["$id"],
                  schema_sha256=hashlib.sha256(schema_bytes).hexdigest(),
                  metadata_version=metadata["version"],
                  validation="JSON schema validation only; not mathematical verification")
    (ROOT / "checks/metadata-results.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
