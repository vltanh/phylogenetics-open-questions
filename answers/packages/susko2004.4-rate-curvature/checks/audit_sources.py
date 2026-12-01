#!/usr/bin/env python3
"""Static source/pin/correspondence audit. Does not invoke Lean or Comparator."""
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
spec = importlib.util.spec_from_file_location("sync_challenge", LEAN / "scripts" / "sync_challenge.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)

def stripped(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)

def main():
    impl = list((LEAN / "RateCurvature").glob("*.lean"))
    out = LEAN / "palomar" / "RateCurvature"
    for path in impl + [out / "Solution.lean"]:
        text = stripped(path.read_text())
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", text), path
    challenge = (out / "Challenge.lean").read_text()
    assert challenge == sync.render(False), "Challenge drift"
    assert (out / "Solution.lean").read_text() == sync.render(True), "Solution drift"
    assert challenge.count("\n  sorry\n") == len(sync.TARGETS)
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    cfg = json.loads((out / "comparator.json").read_text())
    assert cfg["theorem_names"] == ["RateCurvatureChallenge." + x[0] for x in sync.TARGETS]
    assert cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "RateCurvature"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    meta = (out / "formalization.yaml").read_text()
    for name, _, _ in sync.TARGETS:
        assert "RateCurvatureChallenge." + name in meta
    for path in impl + [out / "Challenge.lean", out / "Solution.lean"]:
        text = stripped(path.read_text())
        for l, r in [("(", ")"), ("[", "]"), ("{", "}")]:
            assert text.count(l) == text.count(r), (path, l)
    print(f"PASS: {len(sync.TARGETS)} copied definitions/signature obligations match; pins and metadata match.")
    print("PASS: implementation/Solution have no proof holes or custom axioms; Challenge imports only Mathlib.")
    print("Static checks only: Lean, kernel, axiom audit, and Comparator were not run.")

if __name__ == "__main__":
    main()
