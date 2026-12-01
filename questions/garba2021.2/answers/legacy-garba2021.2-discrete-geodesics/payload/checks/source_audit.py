#!/usr/bin/env python3
"""Static alignment and admission audit. This does not invoke or emulate Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
NS = "CollisionRegularization"
subprocess.run([sys.executable, str(LEAN/"scripts/sync_challenge.py"), "--check"], check=True)
implementation = list((LEAN/NS).glob("*.lean"))
solution = LEAN/"palomar"/NS/"Solution.lean"
for file in implementation + [solution]:
    source = file.read_text()
    assert not re.search(r"\b(sorry|admit|sorryAx)\b", source), file
    assert not re.search(r"(?m)^\s*(axiom|opaque)\b", source), file
    assert "import CollisionRegularization.Challenge" not in source, file
challenge = (LEAN/"palomar"/NS/"Challenge.lean").read_text()
assert "import CollisionRegularization" not in challenge
comparator = json.loads((LEAN/"palomar"/NS/"comparator.json").read_text())
assert len(comparator["theorem_names"]) == 23
assert len(re.findall(r"\bsorry\b", challenge)) == 23
assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
manifest = json.loads((LEAN/"lake-manifest.json").read_text())
assert manifest["name"] == NS
mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
assert (LEAN/"lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
metadata = yaml.safe_load((LEAN/"palomar"/NS/"formalization.yaml").read_text())
assert {s["lean"] for s in metadata["alignment"]["statements"]} == set(comparator["theorem_names"])
assert metadata["status"]["sorry_count"] == 0
report = {
    "status": "passed", "implementation_modules": len(implementation),
    "implementation_theorems": sum(len(re.findall(r"(?m)^theorem\s", p.read_text())) for p in implementation),
    "independent_targets": 23, "implementation_admissions": 0,
    "challenge_goals": 23,
    "compiled": False, "kernel_checked": False, "comparator_executed": False,
    "scope": "Exact source synchronization, admission scan, dependency and metadata target checks only."
}
(ROOT/"checks/source-audit.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps(report, indent=2))
