#!/usr/bin/env python3
"""Check exact definition/target synchronization and obvious proof holes; do not invoke Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[1]
L = ROOT / "lean"
PAL = L / "palomar/CavenderCalibration"


def shared(text):
    return text.split("-- BEGIN SHARED DEFINITIONS\n")[1].split("-- END SHARED DEFINITIONS\n")[0]


def header(text, name):
    match = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    assert match, name
    end = text.index(" := by", match.start())
    return text[match.start():end]


def main():
    challenge = (PAL / "Challenge.lean").read_text()
    solution = (PAL / "Solution.lean").read_text()
    assert shared(challenge) == shared((L / "CavenderCalibration/Defs.lean").read_text())
    targets = json.loads((ROOT / "docs/targets.json").read_text())
    for target in targets:
        name = target["name"]
        core = (L / f"CavenderCalibration/{target['module']}.lean").read_text()
        assert header(core, name) == header(challenge, name) == header(solution, name) == target["header"], name
    conf = json.loads((PAL / "comparator.json").read_text())
    assert conf["theorem_names"] == ["CavenderCalibrationChallenge." + x["name"] for x in targets]
    assert conf["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
    assert conf["enable_nanoda"] is True
    for path in list((L / "CavenderCalibration").glob("*.lean")) + [PAL / "Solution.lean"]:
        text = re.sub(r"/-.*?-/", "", path.read_text(), flags=re.S)
        text = re.sub(r"--[^\n]*", "", text)
        assert not re.search(r"\b(sorry|admit|axiom|unsafe|native_decide)\b", text), path
    assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
    metadata = json.loads((PAL / "formalization.yaml").read_text())
    assert len(metadata["alignment"]["statements"]) == len(targets)
    print(f"PASS: shared definitions and {len(targets)} exact core/Challenge/Solution theorem signatures.")
    print("PASS: no obvious proof holes or custom axioms outside intentional Challenge obligations.")
    print("This is a source check, not Lean elaboration or kernel verification.")


if __name__ == "__main__":
    main()
