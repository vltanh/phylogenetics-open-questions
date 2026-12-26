#!/usr/bin/env python3
"""Static source audit only: no Lean process is invoked."""
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / "lean"


def code_only(text):
    text = re.sub(r"/-.*?-/", "", text, flags=re.S)
    return re.sub(r"--[^\n]*", "", text)


def run():
    subprocess.run([sys.executable, str(LEAN / "scripts/sync_challenge_defs.py"), "--check"], check=True)
    implementation = sorted((LEAN / "ResistanceKalmanson").glob("*.lean"))
    solution = LEAN / "palomar/ResistanceKalmanson/Solution.lean"
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide)\b")
    for path in implementation + [solution]:
        source = code_only(path.read_text())
        found = forbidden.search(source)
        if found:
            raise AssertionError(f"Forbidden token in {path.name}: {found.group()}")
        assert "import ResistanceKalmanson.Challenge" not in source
    challenge = code_only((LEAN / "palomar/ResistanceKalmanson/Challenge.lean").read_text())
    assert re.findall(r"^(?:public )?import (.*)$", challenge, re.M) == ["Mathlib"]
    comparator = json.loads((LEAN / "palomar/ResistanceKalmanson/comparator.json").read_text())
    challenge_holes = len(re.findall(r"\bsorry\b", challenge))
    assert challenge_holes == len(comparator["theorem_names"])
    assert comparator["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    assert manifest["name"] == "ResistanceKalmanson"
    report = {"source_audit": "PASS", "implementation_modules": len(implementation),
              "palomar_targets": len(comparator["theorem_names"]),
              "solution_proof_holes": 0, "intentional_challenge_holes": challenge_holes}
    (ROOT / "checks/source-audit.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    run()
