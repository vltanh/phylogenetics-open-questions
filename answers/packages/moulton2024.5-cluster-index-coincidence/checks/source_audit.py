#!/usr/bin/env python3
"""Source consistency only: this does not elaborate or kernel-check Lean."""
import json
from pathlib import Path
import re
import yaml
import jsonschema
from interface_targets import TARGETS
from sync_interfaces import ROOT, LIB, OUT, shared_definitions, signature


def normalize(s):
    return " ".join(s.split())


challenge = (OUT / "Challenge.lean").read_text()
solution = (OUT / "Solution.lean").read_text()
copied = challenge.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
    "-- END SHARED DEFINITIONS", 1)[0].rstrip()
assert copied == shared_definitions(), "independent definitions drifted"
assert "import ClusterCoincidence" not in challenge, "Challenge imports the proof library"
assert "Challenge" not in "\n".join(l for l in solution.splitlines() if l.startswith("import "))
for name, module, _, _, _ in TARGETS:
    expected = normalize(signature(name, module))
    for label, text in [("Challenge", challenge), ("Solution", solution)]:
        found = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*?\s*:=\s*by\b", text, re.M)
        assert found, (label, name)
        actual = normalize(re.sub(r"\s*:=\s*by$", "", found.group()))
        assert expected == actual, (label, name, "signature mismatch")
for path in [*LIB.glob("*.lean"), OUT / "Solution.lean"]:
    text = re.sub(r"/-[\s\S]*?-/", "", path.read_text())
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
assert len(re.findall(r"\bsorry\b", challenge)) == len(TARGETS)
cfg = json.loads((OUT / "comparator.json").read_text())
assert cfg["theorem_names"] == ["ClusterCoincidenceChallenge." + t[0] for t in TARGETS]
assert cfg["definition_names"] == []
assert cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
assert (ROOT / "lean/lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
manifest = json.loads((ROOT / "lean/lake-manifest.json").read_text())
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
metadata = yaml.safe_load((OUT / "formalization.yaml").read_text())
schema = json.loads((ROOT / "checks/schema/formalization-v0.4.schema.json").read_text())
jsonschema.validate(metadata, schema)
assert len(metadata["alignment"]["statements"]) == len(TARGETS)
print(json.dumps({"status": "source checks passed", "matched_targets": len(TARGETS),
                  "copied_definitions": len(re.findall(r"^def (\w+)", copied, re.M)),
                  "metadata_schema": "v0.4"}, indent=2))
