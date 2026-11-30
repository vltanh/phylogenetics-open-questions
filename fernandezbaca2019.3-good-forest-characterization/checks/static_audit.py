#!/usr/bin/env python3
"""Source correspondence checks; expressly not a Lean elaboration check."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
pal = root / "lean/palomar/GoodForest"
pattern = r"^theorem\s+(\w+)([\s\S]*?) := by"


def signatures(path):
    return {n: re.sub(r"\s+", " ", s).strip() for n, s in
            re.findall(pattern, path.read_text(), flags=re.M)}


challenge = signatures(pal / "Challenge.lean")
solution = signatures(pal / "Solution.lean")
assert challenge == solution
config = json.loads((pal / "comparator.json").read_text())
assert set(config["theorem_names"]) == {"GoodForestChallenge." + n for n in challenge}
proof_paths = list((root / "lean/GoodForest").glob("*.lean")) + [pal / "Solution.lean"]
for path in proof_paths:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", path.read_text()), path
library = {}
for path in (root / "lean/GoodForest").glob("*.lean"):
    library.update(signatures(path))
for name, signature in challenge.items():
    assert library[name] == signature, name
assert set(re.findall(r"^import (.+)$", (pal / "Challenge.lean").read_text(), re.M)) == {
    "GoodForest.Defs", "GoodForest.Models", "GoodForest.DynamicDefs"}
report = {
    "status": "passed", "matched_targets": len(challenge),
    "proof_placeholders": 0, "lean_compilation": "not run",
    "comparator": "not run",
    "paper_scope": "numbered graph results; standard greedy implementation and machine complexity are excluded",
}
(root / "checks/static_audit.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps(report, indent=2))
