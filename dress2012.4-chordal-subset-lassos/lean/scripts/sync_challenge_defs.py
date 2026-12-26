#!/usr/bin/env python3
"""Generate or check independent Mathlib-only Challenge and exact wrappers."""
from pathlib import Path
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "palomar/ChordalLassos"
TARGETS = [
    ("cover_erase", "Core", "B G hx hc hv hs hsi"),
    ("chordal_cover_iff_triplet", "Core", "B G S hch"),
    ("parent_quartets", "Shelling", "B hs cxy cxz cyz"),
    ("closure_extension", "Shelling", "hy hz hyz hc hq"),
    ("fresh_card", "Shelling", "hOn hx hyz"),
    ("tight_shelling", "Shelling", "B G S hsize hch hc"),
    ("quartet_value_forced", "Metric", "he hf hstrict hequal hab hcw haw hbc hbw"),
    ("complete_closure_unique", "Metric", "hc hd he hf hq hobs"),
    ("tight_distance_certificate", "Metric", "B G S hsize hch hc"),
    ("opposite_attachment_invariance", "Metric", "a b middle t sa sb hopposite"),
]


def header(name, module):
    text = (ROOT / f"ChordalLassos/{module}.lean").read_text()
    start = text.index("theorem " + name + " ")
    match = re.search(r"\s:=\s", text[start:])
    assert match is not None
    return text[start:start + match.start()].rstrip()


defs = "\n".join(line for line in (ROOT / "ChordalLassos/Defs.lean").read_text().splitlines()
                 if not line.startswith("import ")) + "\n"
preamble = """namespace ChordalLassosChallenge

open ChordalLassos
universe u v
variable {X : Type u} {I : Type v} [DecidableEq X]

"""
challenge = """module

public import Mathlib

/-! Independent challenge. Only Mathlib is imported.
The ten holes are deliberate submission targets, not library proof holes.
The graph-independent binary-tree branch interface is explicit. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
""" + defs + "-- END SHARED DEFINITIONS\n\n" + preamble
solution = """module

public import ChordalLassos.Main

/-! Exact Challenge statements proved by the source-reviewed library.
No Lean compilation or kernel verification has been performed. -/

@[expose] public section

""" + preamble
for name, module, args in TARGETS:
    statement = header(name, module)
    challenge += statement + " := by\n  sorry\n\n"
    solution += statement + " := by\n  exact ChordalLassos." + name + " " + args + "\n\n"
challenge += "end ChordalLassosChallenge\n"
solution += "end ChordalLassosChallenge\n"
comparator = {
    "challenge_module": "ChordalLassos.Challenge",
    "solution_module": "ChordalLassos.Solution",
    "theorem_names": ["ChordalLassosChallenge." + name for name, _, _ in TARGETS],
    "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
    "enable_nanoda": True,
}
audit = "import ChordalLassos.Main\nimport ChordalLassos.Solution\n\n"
for name, _, _ in TARGETS:
    audit += "#print axioms ChordalLassos." + name + "\n"
    audit += "#print axioms ChordalLassosChallenge." + name + "\n"
generated = {
    DEST / "Challenge.lean": challenge,
    DEST / "Solution.lean": solution,
    DEST / "comparator.json": json.dumps(comparator, indent=2) + "\n",
    ROOT / "scripts/Audit.lean": audit,
}
if "--check" in sys.argv:
    for path, content in generated.items():
        assert path.read_text() == content, f"stale generated source: {path}"
    print(f"PASS: literal definitions, {len(TARGETS)} target headers, wrappers, comparator, and audit match.")
else:
    DEST.mkdir(parents=True, exist_ok=True)
    for path, content in generated.items():
        path.write_text(content)
    print(f"Wrote {len(TARGETS)} independent Challenge targets and exact Solution wrappers.")
