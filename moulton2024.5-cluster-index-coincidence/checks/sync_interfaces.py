#!/usr/bin/env python3
"""Generate independent Challenge and matching Solution signatures from reviewed targets."""
import json
from pathlib import Path
import re
from interface_targets import TARGETS

ROOT = Path(__file__).resolve().parents[1]
LIB = ROOT / "lean/ClusterCoincidence"
OUT = ROOT / "lean/palomar/ClusterCoincidence"


def shared_definitions():
    text = (LIB / "Defs.lean").read_text()
    return text.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split(
        "-- END SHARED DEFINITIONS", 1)[0].rstrip()


def signature(name, module):
    text = (LIB / (module + ".lean")).read_text()
    match = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*?\s*:=\s*by\b", text, re.M)
    if not match:
        raise ValueError(f"could not extract signature: {name}")
    return re.sub(r"\s*:=\s*by$", "", match.group()).rstrip()


def build():
    OUT.mkdir(parents=True, exist_ok=True)
    common = "\nnamespace ClusterCoincidenceChallenge\nopen ClusterCoincidence\n" + \
             "variable {α β V ι : Type*} [DecidableEq α] [DecidableEq β]\n" + \
             "variable [Fintype V] [DecidableEq V] [Fintype ι]\n\n"
    challenge = "import Mathlib\nnoncomputable section\nopen scoped BigOperators Matrix\n\n" + \
                "-- BEGIN SHARED DEFINITIONS\n" + shared_definitions() + \
                "\n-- END SHARED DEFINITIONS\n" + common
    solution = "import ClusterCoincidence.Examples\nimport ClusterCoincidence.RankThree\nnoncomputable section\n" + \
               "open scoped BigOperators Matrix\n" + common
    finite_added = False
    for name, module, finite, proof, source in TARGETS:
        if finite and not finite_added:
            challenge += "variable [Fintype α]\n\n"
            solution += "variable [Fintype α]\n\n"
            finite_added = True
        header = f"/-- {source}. -/\n" + signature(name, module)
        challenge += header + " := by\n  sorry\n\n"
        solution += header + " := by\n  exact ClusterCoincidence." + proof + "\n\n"
    challenge += "end ClusterCoincidenceChallenge\n"
    solution += "end ClusterCoincidenceChallenge\n"
    (OUT / "Challenge.lean").write_text(challenge)
    (OUT / "Solution.lean").write_text(solution)
    defs = re.findall(r"^def (\w+)", shared_definitions(), re.M)
    cfg = {"challenge_module": "ClusterCoincidence.Challenge",
           "solution_module": "ClusterCoincidence.Solution",
           "theorem_names": ["ClusterCoincidenceChallenge." + t[0] for t in TARGETS],
           "definition_names": ["ClusterCoincidence." + d for d in defs],
           "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "enable_nanoda": True}
    (OUT / "comparator.json").write_text(json.dumps(cfg, indent=2) + "\n")
    print(f"Generated {len(TARGETS)} targets and {len(defs)} copied definitions.")


if __name__ == "__main__":
    build()
