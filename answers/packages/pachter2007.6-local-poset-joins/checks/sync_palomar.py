"""Regenerate Challenge and Solution from the public theorem interfaces."""

import json
from pathlib import Path
import re

lean = Path(__file__).resolve().parents[1] / "lean"
directory = lean / "palomar/LocalJoins"
source = (lean / "LocalJoins/Main.lean").read_text()
theorems = dict((name, signature) for signature, name in re.findall(
    r"(?ms)^(theorem (\w+) .*? := by)\n", source,
))
arguments = {
    "oneJoinReachability": "old tail head a b hDifferent",
    "singleJoinOrder": "cols old tail head hOrder hAcyclic hDifferent",
    "mergeOrder": "cols old u v hUnequal hOrder hAcyclic huv hvu hRows",
    "forestPrefixJoins": "old comp S T e hOld hForest hSubset he hFresh",
    "forbiddenPaths": "cols old S hOld _hNew",
    "packingLowerBound": "paths weight mass cut _hWeight hMass hHits hCapacity",
    "starAttachmentTruth": "literals assignment",
}
cfg = json.loads((directory / "comparator.json").read_text())
assert list(theorems) == list(arguments)
assert cfg["theorem_names"] == [f"LocalJoinsChallenge.{name}" for name in theorems]

for side, module in (("Challenge", "Defs"), ("Solution", "Main")):
    blocks = [
        f"module\n\npublic import LocalJoins.{module}\n\n@[expose] public section\n\n"
        "namespace LocalJoinsChallenge\n\nopen LocalJoins\nopen scoped BigOperators"
    ]
    for name, statement in theorems.items():
        proof = "sorry" if side == "Challenge" else f"exact LocalJoins.{name} {arguments[name]}"
        blocks.append(f"{statement}\n  {proof}")
    blocks.append("end LocalJoinsChallenge\n")
    (directory / f"{side}.lean").write_text("\n\n".join(blocks))

audit = ["module", "", "import LocalJoins.Solution", ""]
audit.extend(f"#print axioms {namespace}.{name}"
             for namespace in ("LocalJoins", "LocalJoinsChallenge") for name in theorems)
(lean / "Audit.lean").write_text("\n".join(audit) + "\n")
