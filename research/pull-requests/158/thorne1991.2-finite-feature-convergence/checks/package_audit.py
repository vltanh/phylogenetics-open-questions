#!/usr/bin/env python3
"""Metadata/pins/source audit. Does not import or execute Lean."""
from pathlib import Path
import json
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "lean" / "palomar" / "TKFConvergence"

subprocess.run([sys.executable, str(ROOT / "scripts" / "sync_palomar.py"), "--check"], check=True)
meta = yaml.safe_load((PAL / "formalization.yaml").read_text())
schema = json.loads((ROOT / "checks" / "v0.4.schema.json").read_text())
jsonschema.validate(meta, schema)
config = json.loads((PAL / "comparator.json").read_text())
targets = {name.rsplit(".", 1)[1] for name in config["theorem_names"]}
mapped = {name for entry in meta["alignment"]["statements"] for name in entry["lean"]}
assert targets == mapped and len(targets) == 25
assert len(config["definition_names"]) == 26
assert meta["status"]["kernel_verification"] == "not performed"
assert "not run" in meta["status"]["compilation"]
assert meta["status"]["sorry_count"] == meta["status"]["sorry_in_definitions"] == 0
assert "uncompiled" in meta["review"]["status"]
manifest = json.loads((ROOT / "lean" / "lake-manifest.json").read_text())
assert manifest["name"] == "TKFConvergence"
assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert all(len(p["rev"]) == 40 for p in manifest["packages"])
assert (ROOT / "lean" / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
results = json.loads((ROOT / "checks" / "results.json").read_text())
assert results["histories"] == 7919 and results["factorization_checks"] == 95028
assert results["grid_runs"] == 2235 and results["certified_steps"] == 1537
assert results["status"].startswith("PASS")
assert (ROOT / "docs" / "paper.pdf").read_bytes().startswith(b"%PDF-")
report = {"status": "PASS", "schema": "formalization.yaml v0.4 (included snapshot)",
          "statement_map_complete": True, "immutable_dependency_pins": True,
          "source_sync_checked": True, "lean_executed": False,
          "continuous_optimizer_implemented": False,
          "archive_validation": "scripts/build_submission.py verifies archive payload hashes"}
(ROOT / "checks" / "package-audit.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps(report, indent=2, sort_keys=True))
