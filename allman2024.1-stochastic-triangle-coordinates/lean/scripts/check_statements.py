#!/usr/bin/env python3
"""Check that the independent challenge uses exactly the library definitions.

The two statement lists must agree verbatim up to their proof bodies. This is a
supplement to the kernel/comparator checks, not a replacement for them.
"""
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "TriangleCoordinates/Defs.lean").read_text()
challenge = (root / "palomar/TriangleCoordinates/Challenge.lean").read_text()
solution = (root / "palomar/TriangleCoordinates/Solution.lean").read_text()
marker = "namespace TriangleCoordinatesChallenge\n"
assert challenge.split(marker, 1)[0] == defs + "\n", "Definition drift"
pattern = re.compile(r"^theorem\s+(.*?)\s*:= by", re.M | re.S)
c = pattern.findall(challenge.split(marker, 1)[1])
s = pattern.findall(solution.split(marker, 1)[1])
assert c == s, "Challenge/Solution statement drift"
assert len(c) == 8
assert len(re.findall(r"\bsorry\b", challenge)) == 8
for path in [*root.glob("TriangleCoordinates/*.lean"),
             root / "palomar/TriangleCoordinates/Solution.lean"]:
    code = path.read_text()
    assert not re.search(r"\b(sorry|admit|axiom)\b", code), path
print("Definitions identical; all 8 theorem statements identical; proof files have no placeholders.")
