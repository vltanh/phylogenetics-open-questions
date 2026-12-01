#!/usr/bin/env python3
"""Static package audit only: never invokes or certifies Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "palomar" / "LossThreshold"


def headers(text):
    return {m.group(1): re.sub(r"\s+", " ", m.group(0).removesuffix(" := by")).strip()
            for m in re.finditer(r"^theorem (\w+)\b[\s\S]*? := by", text, re.M)}


def without_comments(text):
    return re.sub(r"--[^\n]*", "", re.sub(r"/-[\s\S]*?-/", "", text))


def main():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert headers(challenge) == headers(solution)
    expected_imports = ["LossThreshold.Defs", "LossThreshold.DilutionDefs", "LossThreshold.CycleDefs"]
    assert re.findall(r"^import (.+)$", challenge, re.M) == expected_imports
    for name in ("Defs.lean", "DilutionDefs.lean", "CycleDefs.lean"):
        text = without_comments((ROOT / "LossThreshold" / name).read_text())
        assert not re.search(r"^\s*(theorem|lemma|axiom)\b", text, re.M)
    config = json.loads((PAL / "comparator.json").read_text())
    targets = config["theorem_names"]
    assert targets == ["LossThresholdChallenge." + n for n in headers(challenge)]
    proof_files = list((ROOT / "LossThreshold").glob("*.lean")) + [PAL / "Solution.lean"]
    for path in proof_files:
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",
                             without_comments(path.read_text())), path
    assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == len(targets)
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    assert manifest["name"] == "LossThreshold"
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    assert mathlib["rev"] == "31ce06eaadf4a200c0e1407c5f10953cf606b8f8"
    assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    print(f"PASS: {len(targets)} identical Challenge/Solution statement targets;")
    print("      theorem-free Challenge imports; no proof admissions/custom axioms;")
    print("      pinned Mathlib manifest. Lean compilation and kernel audit remain pending.")


if __name__ == "__main__":
    main()
