#!/usr/bin/env python3
"""Copy independent models, exact theorem headers, and actual solution proofs.

The five row-embedding construction lemmas remain proved in Challenge: the
literal alignment definition uses them to inhabit its validity fields. All
instances and other definition-construction code are copied unchanged.
No canonical-library import or assumed-calibration wrapper is used.
"""
from pathlib import Path
import hashlib
import json
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
NS = "EnsembleCoverage"
SOURCES = ("Defs", "Validation", "Adaptive", "Termination", "Counterexample")
HELPERS = {"leftPosition_lt", "rightPosition_lt", "leftPosition_strict",
           "rightPosition_strict", "positions_cover"}
DECL = re.compile(r"^(?:@\[[^\n]*\]\s*)?(private )?theorem (\w+)\b", re.M)


def separator(block):
    depth = {"(": 0, "[": 0, "{": 0}
    closes = {")": "(", "]": "[", "}": "{"}
    for i, ch in enumerate(block):
        if block[i:i+2] == ":=" and not any(depth.values()):
            return i
        if ch in depth:
            depth[ch] += 1
        elif ch in closes:
            depth[closes[ch]] -= 1
            assert depth[closes[ch]] >= 0
    raise AssertionError("No top-level proof separator: " + block[:120])


targets, helpers = [], []
challenge = "module\n\npublic import Mathlib\n\n@[expose] public section\n\nnamespace EnsembleCoverageChallenge\n"
solution = "module\n\npublic import Mathlib\n\n@[expose] public section\n\nnamespace EnsembleCoverageChallenge\n"
for module in SOURCES:
    text = (ROOT / NS / (module + ".lean")).read_text()
    body = text.split("namespace " + NS + "\n", 1)[1].rsplit("end " + NS, 1)[0]
    replacements = []
    for match in DECL.finditer(body):
        start = match.start()
        # Find the next nonempty, unindented top-level line after this header.
        # Header continuation and proof lines are indented in these sources.
        cursor = body.find("\n", match.end()) + 1
        end = len(body)
        while cursor > 0 and cursor < len(body):
            stop = body.find("\n", cursor)
            if stop < 0:
                stop = len(body)
            line = body[cursor:stop]
            if line and not line[0].isspace():
                end = cursor
                break
            cursor = stop + 1
        block = body[start:end]
        proof_start = separator(block)
        header = block[:proof_start].rstrip()
        name = match.group(2)
        entry = {"name": name, "module": module,
                 "header_sha256": hashlib.sha256(header.encode()).hexdigest()}
        if name in HELPERS:
            helpers.append(entry)
        elif match.group(1):
            replacements.append((start, end, ""))
        else:
            targets.append(entry)
            replacements.append((start, end, header + " := by\n  sorry\n\n"))
    cbody = body
    for start, end, value in reversed(replacements):
        cbody = cbody[:start] + value + cbody[end:]
    challenge += "\nsection " + module + "\n" + cbody + "end " + module + "\n"
    solution += "\nsection " + module + "\n" + body + "end " + module + "\n"
challenge += "\nend EnsembleCoverageChallenge\n"
solution += "\nend EnsembleCoverageChallenge\n"
assert len({t["name"] for t in targets}) == len(targets)
assert {t["name"] for t in helpers} == HELPERS

config = {"challenge_module": NS + ".Challenge", "solution_module": NS + ".Solution",
          "theorem_names": [NS + "Challenge." + t["name"] for t in targets + helpers],
          "definition_names": [],
          "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
          "enable_nanoda": True}
audit = """module

public meta import Lean.Elab.Command
import all EnsembleCoverage.Defs
import all EnsembleCoverage.Validation
import all EnsembleCoverage.Adaptive
import all EnsembleCoverage.Termination
import all EnsembleCoverage.Counterexample
import all EnsembleCoverage.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`EnsembleCoverage).isPrefixOf m && m != `EnsembleCoverage.Challenge then
      for c in d.constNames do
        for ax in (← liftCoreM <| Lean.collectAxioms c) do
          unless ax ∈ allowed do throwError m!"{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in the library and its Solution."
"""
outputs = {
    ROOT / "palomar" / NS / "Challenge.lean": challenge,
    ROOT / "palomar" / NS / "Solution.lean": solution,
    ROOT / "palomar" / NS / "comparator.json": json.dumps(config, indent=2) + "\n",
    ROOT / "scripts" / "targets.json": json.dumps(targets, indent=2) + "\n",
    ROOT / "scripts" / "construction-helpers.json": json.dumps(helpers, indent=2) + "\n",
    ROOT / "scripts" / "Audit.lean": audit,
}
check = "--check" in sys.argv
for path, value in outputs.items():
    if check:
        assert path.read_text() == value, "Interface drift: " + str(path)
    else:
        path.write_text(value)
for path in list((ROOT / NS).glob("*.lean")) + [ROOT / "palomar" / NS / "Solution.lean"]:
    text = re.sub(r"/\-.*?\-/", "", path.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", text), path
assert len(re.findall(r"\bsorry\b", challenge)) == len(targets)
assert "import EnsembleCoverage." not in challenge + solution
print(json.dumps({"targets": len(targets), "proved_construction_helpers": len(helpers),
                  "headers": "exact source copies", "definitions": "independent copies",
                  "solution": "actual copied proof scripts",
                  "mode": "check" if check else "write"}))
