#!/usr/bin/env python3
"""Static packaging checks. This does not compile or validate Lean proof terms."""
import json
import re
from pathlib import Path

from prepare_challenge import HEADERS

ROOT = Path(__file__).resolve().parents[1]
PALOMAR = ROOT / "palomar" / "SprtaAugmentation"
defs = (ROOT / "SprtaAugmentation" / "Defs.lean").read_text()
challenge = (PALOMAR / "Challenge.lean").read_text()
solution = (PALOMAR / "Solution.lean").read_text()
assert challenge.startswith(defs), "Challenge definitions differ from the implementation"
assert "import SprtaAugmentation.Challenge" not in solution


def without_comments(source):
    return re.sub(r"--[^\n]*", "", re.sub(r"/\-.*?\-/", "", source, flags=re.S))


for name, header, proof in HEADERS:
    assert header + " := by\n  sorry" in challenge, name
    assert header + " := by\n  " + proof in solution, name
for file in [ROOT / "SprtaAugmentation" / "Defs.lean",
             ROOT / "SprtaAugmentation" / "Main.lean", PALOMAR / "Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom|unsafe)\b", without_comments(file.read_text())), file
assert len(re.findall(r"\bsorry\b", without_comments(challenge))) == 4
print(json.dumps({"definitions_byte_identical": True, "theorem_headers_identical": 4,
                  "implementation_placeholders": 0, "challenge_goals": 4,
                  "compiled": False, "comparator_run": False}, indent=2))
