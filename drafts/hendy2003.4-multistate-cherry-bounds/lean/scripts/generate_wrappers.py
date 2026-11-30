#!/usr/bin/env python3
"""Regenerate independent statement wrappers from the reviewed target manifest."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
TARGETS = ROOT / "docs/targets.json"
targets = json.loads(TARGETS.read_text())
defs = (ROOT / "lean/CherryBounds/Defs.lean").read_text()
shared = defs.split("-- BEGIN SHARED DEFINITIONS\n", 1)[1].split("-- END SHARED DEFINITIONS", 1)[0]

challenge = """import Mathlib

/-! Independent statement specification. Only the Challenge contains intentional
proof placeholders. Implementation and Solution are complete uncompiled drafts. -/
namespace CherryBounds
noncomputable section
open Finset
universe u v w
-- BEGIN SHARED DEFINITIONS
""" + shared + """-- END SHARED DEFINITIONS
end
end CherryBounds

namespace CherryBoundsChallenge
noncomputable section
open Finset CherryBounds
universe u v w

"""
solution = """import CherryBounds.Main

namespace CherryBoundsChallenge
noncomputable section
open Finset CherryBounds
universe u v w

"""
previous = None
for target in targets:
    module, name = target["module"], target["name"]
    source = (ROOT / f"lean/CherryBounds/{module}.lean").read_text()
    found = re.search(r"^theorem " + re.escape(name) + r"\b[\s\S]*? := by", source, re.M)
    assert found, name
    header = found.group(0).removesuffix(" := by")
    assert header == target["header"], (name, "review changed declaration before regenerating")
    if module != previous:
        if previous is not None:
            challenge += f"end {previous}Targets\n\n"
            solution += f"end {previous}Targets\n\n"
        opening = f"section {module}Targets\n" + "\n".join(target["context"]) + "\n\n"
        challenge += opening
        solution += opening
        previous = module
    challenge += header + " := by\n  sorry\n\n"
    solution += header + f" := by\n  apply CherryBounds.{name} <;> assumption\n\n"
ending = f"end {previous}Targets\n\nend\nend CherryBoundsChallenge\n"
out = ROOT / "lean/palomar/CherryBounds"
(out / "Challenge.lean").write_text(challenge + ending)
(out / "Solution.lean").write_text(solution + ending)
(out / "comparator.json").write_text(json.dumps({
    "challenge_module": "CherryBounds.Challenge", "solution_module": "CherryBounds.Solution",
    "theorem_names": ["CherryBoundsChallenge." + t["name"] for t in targets],
    "definition_names": [], "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True}, indent=2) + "\n")
(ROOT / "lean/scripts/Audit.lean").write_text("import CherryBounds.Solution\n\n" + "\n".join(
    "#print axioms CherryBoundsChallenge." + t["name"] for t in targets) + "\n")
print(f"Generated {len(targets)} matching target wrappers; no Lean invocation.")
