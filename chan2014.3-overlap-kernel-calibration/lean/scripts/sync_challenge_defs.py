#!/usr/bin/env python3
"""Check, or regenerate, the independent Palomar interface (not a Lean check)."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
PAL = ROOT / "palomar/KernelCalibration"


def expected():
    targets = json.loads((PAL / "targets.json").read_text())
    defs = (ROOT / "KernelCalibration/Defs.lean").read_text()
    begin, end = "-- BEGIN SHARED DEFINITIONS", "-- END SHARED DEFINITIONS"
    shared = defs[defs.index(begin):defs.index(end) + len(end)]
    challenge = "import Mathlib\n\n/-! Independent statements; intentional theorem placeholders only. -/\n\n"
    challenge += shared + "\n\nnamespace KernelCalibrationChallenge\n\nopen KernelCalibration\nopen scoped BigOperators\n\n"
    solution = "import KernelCalibration.Main\n\n/-! Exact copies of the Challenge statements, with proof terms from the library. -/\n\n"
    solution += "namespace KernelCalibrationChallenge\n\nopen KernelCalibration\nopen scoped BigOperators\n\n"
    for target in targets:
        text = (ROOT / f"KernelCalibration/{target['module']}.lean").read_text()
        match = re.search(r"^theorem " + re.escape(target["name"]) + r"\b[\s\S]*? := by", text, re.M)
        if match is None:
            raise ValueError(f"Cannot locate header of {target['name']}")
        header = match.group(0)
        comment = f"/-- {target['paper']}. -/\n"
        challenge += comment + header + "\n  sorry\n\n"
        solution += comment + header + f"\n  exact KernelCalibration.{target['name']} {target['arguments']}\n\n"
    challenge += "end KernelCalibrationChallenge\n"
    solution += "end KernelCalibrationChallenge\n"
    comparator = {
        "challenge_module": "KernelCalibration.Challenge",
        "solution_module": "KernelCalibration.Solution",
        "theorem_names": ["KernelCalibrationChallenge." + t["name"] for t in targets],
        "definition_names": [],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import KernelCalibration.Main\n\n-- Pending compilation: this file is a runnable audit, not a recorded kernel result.\n"
    audit += "\n".join("#print axioms KernelCalibration." + t["name"] for t in targets) + "\n"
    return targets, {
        PAL / "Challenge.lean": challenge,
        PAL / "Solution.lean": solution,
        PAL / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        ROOT / "scripts/Audit.lean": audit,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    targets, outputs = expected()
    mismatches = []
    for path, text in outputs.items():
        if args.write:
            path.write_text(text)
        elif not path.exists() or path.read_text() != text:
            mismatches.append(str(path.relative_to(ROOT)))
    if mismatches:
        raise SystemExit("Out of sync: " + ", ".join(mismatches))
    core = sorted((ROOT / "KernelCalibration").glob("*.lean")) + [PAL / "Solution.lean"]
    for path in core:
        text = path.read_text()
        if re.search(r"\b(sorry|admit|sorryAx)\b|^\s*axiom\s", text, re.M):
            raise SystemExit(f"Admission or custom axiom token in {path}")
    challenge = (PAL / "Challenge.lean").read_text()
    assert len(re.findall(r"^  sorry$", challenge, re.M)) == len(targets)
    assert challenge.splitlines()[0] == "import Mathlib"
    print(json.dumps({"status": "source-interface-check-passed", "targets": len(targets),
                      "core_lean_files": len(core), "core_admission_tokens": 0,
                      "lean_compiled": False, "comparator_run": False}, indent=2))


if __name__ == "__main__":
    main()
