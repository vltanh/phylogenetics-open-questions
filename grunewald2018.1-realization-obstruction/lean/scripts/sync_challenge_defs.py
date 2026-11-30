#!/usr/bin/env python3
"""Generate/check independent Mathlib-only Challenge and solution wrappers."""
from pathlib import Path
import json, re, sys

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT.parent
DEST = ROOT / "palomar/TripletRealization"
TARGETS = [
    ("certificate_twoConnected", "Core", "hn hs hc"),
    ("shape_count", "Core", "T"),
    ("no_cover_by_cardinality", "Core", "hcount T hsize median"),
    ("no_local_injection", "Core", "F hbad T hsize median"),
    ("hall_iff_pair_deleted", "Core", "hC"),
    ("decomposition_count", "Core", "hsize hq he"),
    ("necklace_count_gap", "Core", "m hm"),
    ("eight_vertex_obstruction", "Main", ""),
    ("repaired_count_obstruction", "Main", ""),
    ("repaired_local_capacity", "Main", ""),
    ("repaired_no_realization", "Main", "R hmedian"),
    ("repaired_matching_obstruction", "Main", ""),
]

def without_imports(text):
    return "\n".join(line for line in text.splitlines()
                     if not line.startswith("import ")) + "\n"

def header(name, module):
    source = (ROOT / f"TripletRealization/{module}.lean").read_text()
    start = source.index("theorem " + name + " ")
    return source[start:source.index(" := by", start)]

defs = without_imports((ROOT / "TripletRealization/Defs.lean").read_text())
data = without_imports((ROOT / "TripletRealization/GraphData.lean").read_text())
challenge = """module

public import Mathlib

/-! Independent challenge. Only Mathlib is imported.
The holes below are intentional Palomar challenge goals, not library proofs.
Tree-median necessity is an explicit parameter of the conditional target.
No construction of a phylogenetic tree is replaced by a numerical definition. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
""" + defs + "\n" + data + """-- END SHARED DEFINITIONS

namespace TripletRealizationChallenge

open TripletRealization
open scoped BigOperators

"""
solution = """module

public import TripletRealization.Main

/-! Exact challenge statements, proved using the source-reviewed library.
Lean elaboration and kernel verification have not been run. -/

@[expose] public section

namespace TripletRealizationChallenge

open TripletRealization
open scoped BigOperators

"""
for name, module, args in TARGETS:
    h = header(name, module)
    challenge += h + " := by\n  sorry\n\n"
    solution += h + " := by\n  exact TripletRealization." + name
    if args:
        solution += " " + args
    solution += "\n\n"
challenge += "end TripletRealizationChallenge\n"
solution += "end TripletRealizationChallenge\n"
comparator = {
    "challenge_module": "TripletRealization.Challenge",
    "solution_module": "TripletRealization.Solution",
    "theorem_names": ["TripletRealizationChallenge." + row[0] for row in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
generated = {
    DEST / "Challenge.lean": challenge,
    DEST / "Solution.lean": solution,
    DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
}
if "--check" in sys.argv:
    for path, contents in generated.items():
        assert path.read_text() == contents, f"stale generated file: {path}"
    print(f"PASS: shared definitions, {len(TARGETS)} statement pairs, and comparator configuration match.")
else:
    DEST.mkdir(parents=True, exist_ok=True)
    for path, contents in generated.items():
        path.write_text(contents)
    audit = "import TripletRealization.Main\nimport TripletRealization.Solution\n\n"
    for name, _, _ in TARGETS:
        audit += "#print axioms TripletRealization." + name + "\n"
        audit += "#print axioms TripletRealizationChallenge." + name + "\n"
    (ROOT / "scripts/Audit.lean").write_text(audit)
    print(f"Wrote {len(TARGETS)} independent challenge goals, solution wrappers, and audit requests.")
