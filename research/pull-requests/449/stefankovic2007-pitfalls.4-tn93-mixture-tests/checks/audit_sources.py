#!/usr/bin/env python3
"""Static source and statement audit. Does not execute Lean or Comparator."""
import importlib.util
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean"
spec = importlib.util.spec_from_file_location("sync", LEAN / "scripts" / "sync_challenge_defs.py")
sync = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sync)


def stripped(text):
    text = re.sub(r"/-[\s\S]*?-/", "", text)
    return re.sub(r"--[^\n]*", "", text)


def main():
    out = LEAN / "palomar" / "TN93Mixture"
    implementation = list((LEAN / "TN93Mixture").glob("*.lean"))
    for path in implementation + [out / "Solution.lean"]:
        assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", stripped(path.read_text())), path
    for path, expected in sync.artifacts().items():
        assert path.read_text() == expected, f"Generated statement drift: {path}"
    challenge = (out / "Challenge.lean").read_text()
    assert challenge.count("\n  sorry\n") == len(sync.THEOREMS)
    assert re.findall(r"(?m)^import (.+)$", challenge) == ["Mathlib"]
    cfg = json.loads((out / "comparator.json").read_text())
    assert cfg["theorem_names"] == ["TN93MixtureChallenge." + n for _, n, _ in sync.THEOREMS]
    assert cfg["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert cfg["enable_nanoda"] is True
    assert (LEAN / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.37.0-rc1"
    manifest = json.loads((LEAN / "lake-manifest.json").read_text())
    assert manifest["name"] == "TN93Mixture"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    metadata = (out / "formalization.yaml").read_text()
    for _, name, _ in sync.THEOREMS:
        assert "TN93MixtureChallenge." + name in metadata
    for path in implementation + [out / "Challenge.lean", out / "Solution.lean"]:
        text = stripped(path.read_text())
        for left, right in [("(", ")"), ("[", "]"), ("{", "}")]:
            assert text.count(left) == text.count(right), (path, left)
    print(f"PASS: {len(sync.THEOREMS)} identical declaration signatures; independent copied definitions;")
    print("pins, comparator targets, metadata entries, and source proof-token scan.")
    print("No Lean compilation, elaboration, kernel audit, Comparator, or NanoDa was run.")


if __name__ == "__main__":
    main()
