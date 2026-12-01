#!/usr/bin/env python3
"""Validate Palomar v0.4 metadata and its exact target inventory; no Lean execution."""
from pathlib import Path
import hashlib
import json
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "lean/palomar/KernelCalibration"


def main():
    schema_path = ROOT / "checks/formalization-v0.4.schema.json"
    schema = json.loads(schema_path.read_text())
    metadata = yaml.safe_load((PAL / "formalization.yaml").read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.validate(metadata, schema)
    targets = json.loads((PAL / "targets.json").read_text())
    comparator = json.loads((PAL / "comparator.json").read_text())
    names = ["KernelCalibrationChallenge." + t["name"] for t in targets]
    assert names == comparator["theorem_names"]
    assert names == [x["lean"] for x in metadata["alignment"]["statements"]]
    assert names == [x["declaration"] for x in metadata["status"]["main_results"]]
    assert metadata["status"]["compiled"] is False
    assert metadata["status"]["kernel_verified"] is False
    assert metadata["status"]["result_status"] == "Partial"
    print(json.dumps({"status": "passed", "schema": "official formalization.yaml v0.4",
                      "schema_sha256": hashlib.sha256(schema_path.read_bytes()).hexdigest(),
                      "aligned_targets": len(names), "lean_compiled": False}, indent=2))


if __name__ == "__main__":
    main()
