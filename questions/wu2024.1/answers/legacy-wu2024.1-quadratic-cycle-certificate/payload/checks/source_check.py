#!/usr/bin/env python3
"""Static checks only; no Lean elaboration or kernel replay is performed."""
import json
from pathlib import Path
import re
import subprocess
import sys
import yaml
import jsonschema
from sync_targets import TARGETS, MODULES, signature

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / "checks/sync_targets.py"), "--check"], check=True)
files = list((ROOT / "lean/CycleCF").glob("*.lean")) + [ROOT / "lean/palomar/CycleCF/Solution.lean"]
for p in files:
    s = re.sub(r"/\-.*?\-/", "", p.read_text(), flags=re.S)
    s = re.sub(r"--[^\n]*", "", s)
    assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", s), p
challenge = (ROOT / "lean/palomar/CycleCF/Challenge.lean").read_text()
solution = (ROOT / "lean/palomar/CycleCF/Solution.lean").read_text()
assert challenge.startswith("import Mathlib\n") and solution.startswith("import Mathlib\n")
assert "import CycleCF" not in challenge and "import CycleCF" not in solution
assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
library = "\n".join((ROOT / f"lean/CycleCF/{m}.lean").read_text() for m in MODULES)
for name in TARGETS:
    assert signature(challenge, name) == signature(solution, name) == signature(library, name), name
config = json.loads((ROOT / "lean/palomar/CycleCF/comparator.json").read_text())
assert config["theorem_names"] == ["CycleCFChallenge." + t for t in TARGETS]
assert set(config["permitted_axioms"]) == {"propext", "Quot.sound", "Classical.choice"}
assert config["enable_nanoda"] is True
manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
assert next(p for p in manifest["packages"] if p["name"] == "mathlib")["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
metadata = yaml.safe_load((ROOT / "lean/palomar/CycleCF/formalization.yaml").read_text())
jsonschema.validate(metadata, json.loads((ROOT / "checks/formalization-v0.4.schema.json").read_text()))
assert len(metadata["alignment"]["statements"]) == len(TARGETS)
print(f"Static source/signature/admission/pin/schema checks passed for {len(TARGETS)} targets.")
print("Not run: Lean elaboration, kernel replay, dependency axiom audit, Comparator, NanoDa.")
