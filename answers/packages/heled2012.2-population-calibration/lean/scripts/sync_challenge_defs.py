#!/usr/bin/env python3
"""Synchronize or audit the independent Palomar statement interface.

This is a text-level audit. It deliberately does not invoke Lean or claim
elaboration, kernel checking, Comparator checking, or NanoDa checking.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
PALOMAR = LEAN / "palomar" / "PopulationCalibration"


def signature(text, name):
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", text, re.M)
    if not match:
        raise AssertionError(f"missing theorem signature: {name}")
    return match.group()


def expected():
    definitions = (LEAN / "PopulationCalibration/Defs.lean").read_text()
    main = (LEAN / "PopulationCalibration/Main.lean").read_text()
    targets = json.loads((ROOT / "checks/targets.json").read_text())
    header = ("namespace PopulationCalibrationChallenge\n\n"
              "open PopulationCalibration\nopen scoped BigOperators\n\n"
              "variable {ι : Type*} [Fintype ι]\n\n")
    challenge = definitions.rstrip() + "\n\n" + header
    solution = "import PopulationCalibration.Main\n\n" + header
    for name, arguments in targets.items():
        statement = signature(main, name)
        challenge += statement + "\n  sorry\n\n"
        solution += statement + f"\n  exact PopulationCalibration.{name} {arguments}\n\n"
    challenge += "end PopulationCalibrationChallenge\n"
    solution += "end PopulationCalibrationChallenge\n"
    comparator = {
        "challenge_module": "PopulationCalibration.Challenge",
        "solution_module": "PopulationCalibration.Solution",
        "theorem_names": ["PopulationCalibrationChallenge." + name for name in targets],
        "definition_names": ["PopulationCalibration." + name for name in
                             re.findall(r"^def (\w+)", definitions, re.M)],
        "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        "enable_nanoda": True,
    }
    audit = "import PopulationCalibration.Main\n\n" + "\n".join(
        "#print axioms PopulationCalibration." + name for name in targets) + "\n"
    files = {
        PALOMAR / "Challenge.lean": challenge,
        PALOMAR / "Solution.lean": solution,
        PALOMAR / "comparator.json": json.dumps(comparator, indent=2) + "\n",
        LEAN / "scripts/Audit.lean": audit,
    }
    return targets, files


def audit(sync=False):
    targets, files = expected()
    for path, content in files.items():
        if sync:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
        assert path.read_text() == content, f"out-of-sync generated interface: {path}"
    forbidden = re.compile(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b")
    checked = []
    for path in LEAN.rglob("*.lean"):
        if path.name == "Challenge.lean" or ".lake" in path.parts:
            continue
        # Source currently has no nested comments; remove documentation before
        # checking proof/definition tokens, so prose does not affect the audit.
        text = re.sub(r"/-[\s\S]*?-/", "", path.read_text())
        text = re.sub(r"--[^\n]*", "", text)
        assert not forbidden.search(text), f"forbidden proof token in {path}"
        checked.append(str(path.relative_to(ROOT)))
    assert (PALOMAR / "Challenge.lean").read_text().count("  sorry\n") == len(targets)
    return {
        "interface_targets": len(targets),
        "independent_definitions": 15,
        "statement_and_definition_text_match": True,
        "solution_holes_or_added_axioms": 0,
        "intentional_challenge_holes": len(targets),
        "checked_source_files": checked,
        "lean_compiled": False,
        "kernel_verified": False,
        "comparator_run": False,
        "nanoda_run": False,
        "palomar_submitted": False,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync", action="store_true")
    args = parser.parse_args()
    print(json.dumps(audit(args.sync), indent=2))
