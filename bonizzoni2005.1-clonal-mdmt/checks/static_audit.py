#!/usr/bin/env python3
"""Integrity and metadata checks only; deliberately does not compile Lean."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lean" / "scripts"))
from sync_package import TARGETS, outputs


def remove_comments(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    destination = ROOT / "lean" / "palomar" / "ClonalMDMT"
    for name, expected in outputs().items():
        assert (destination / name).read_text() == expected, f"out of sync: {name}"
    defs = (ROOT / "lean" / "ClonalMDMT" / "Defs.lean").read_text()
    challenge = (destination / "Challenge.lean").read_text()
    assert challenge.startswith(defs + "\n")
    assert not re.search(r"(?m)^import ClonalMDMT\.", challenge)
    production = list((ROOT / "lean" / "ClonalMDMT").glob("*.lean"))
    production += [destination / "Solution.lean"]
    for file in production:
        code = remove_comments(file.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", code), file
    assert len(re.findall(r"\bsorry\b", remove_comments(challenge))) == len(TARGETS)
    schema_validated = False
    if importlib.util.find_spec("yaml") and importlib.util.find_spec("jsonschema"):
        import yaml
        import jsonschema
        metadata = yaml.safe_load((destination / "formalization.yaml").read_text())
        schema = json.loads((ROOT / "checks" / "formalization-v0.4.schema.json").read_text())
        jsonschema.validate(metadata, schema)
        schema_validated = True
        assert len(metadata["alignment"]["statements"]) == len(TARGETS)
    else:
        raise RuntimeError("PyYAML and jsonschema are required for metadata validation")
    report = {"status": "passed", "statement_pairs": len(TARGETS),
              "canonical_definitions_identical": True,
              "independent_challenge": True, "production_admissions": 0,
              "official_v04_metadata_schema_validated": schema_validated,
              "lean_compiled": False, "kernel_audit_run": False,
              "comparator_run": False, "nanoda_run": False,
              "palomar_submitted": False}
    (ROOT / "checks" / "static_audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
