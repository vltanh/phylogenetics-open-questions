#!/usr/bin/env python3
"""Validate official metadata and exact alignment targets, without invoking Lean."""
from pathlib import Path
import json
import jsonschema
from referencing import Registry, Resource
import yaml

ROOT = Path(__file__).resolve().parents[1]
P = ROOT / "lean/palomar/ReversibleTimes"
schema = json.loads((P / "formalization.schema.json").read_text())
v04 = json.loads((P / "v0.4.schema.json").read_text())
registry = Registry().with_resources([
    (schema["$id"], Resource.from_contents(schema)),
    (v04["$id"], Resource.from_contents(v04)),
])
data = yaml.safe_load((P / "formalization.yaml").read_text())
jsonschema.validators.validator_for(v04)(v04, registry=registry).validate(data)
targets = json.loads((P / "comparator.json").read_text())["theorem_names"]
assert [x["lean"] for x in data["alignment"]["statements"]] == targets
assert data["status"]["sorry_count"] == 0
print(f"Official v0.4 metadata valid; {len(targets)} alignment targets match Comparator.")
