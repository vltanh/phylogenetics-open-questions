#!/usr/bin/env python3
"""Check copied definitions and every comparator Challenge/Solution statement."""
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
start, end = "-- BEGIN SHARED DEFINITIONS\n", "-- END SHARED DEFINITIONS"

def shared(path):
    return path.read_text().split(start, 1)[1].split(end, 1)[0]

a = shared(root / "CompatibleOrderings/Defs.lean")
package = root / "palomar/CompatibleOrderings"
challenge = package / "Challenge.lean"
solution = package / "Solution.lean"
b = shared(challenge)
assert a == b, "Challenge definitions differ from the library"

def statements(path):
    source = path.read_text().split("namespace CompatibleOrderingsChallenge", 1)[1]
    matches = re.findall(r"^theorem\s+(\w+)\b(.*?)\s*:=\s*by", source, re.M | re.S)
    result = {name: " ".join(header.split()) for name, header in matches}
    assert len(result) == len(matches), "Duplicate theorem name"
    return result

c, s = statements(challenge), statements(solution)
assert c.keys() == s.keys(), "Challenge/Solution theorem sets differ"
for name in c:
    assert c[name] == s[name], f"Challenge/Solution statement differs: {name}"

config = json.loads((package / "comparator.json").read_text())
expected = {"CompatibleOrderingsChallenge." + name for name in c}
assert set(config["theorem_names"]) == expected, "Comparator theorem list differs"
assert len(config["theorem_names"]) == len(expected), "Duplicate comparator target"
assert len(expected) == 10, "Expected ten independent challenge statements"
assert not re.search(r"\b(?:sorry|admit|axiom)\b", solution.read_text()), \
    "Solution contains a proof placeholder or project axiom"
assert not re.search(r"^\s*(?:public\s+)?import\s+CompatibleOrderings\.",
                     challenge.read_text(), re.M), "Challenge imports the solution library"
print(f"PASS: identical shared definitions and all {len(expected)} Challenge/Solution statements; "
      "comparator targets agree; standalone Challenge")
