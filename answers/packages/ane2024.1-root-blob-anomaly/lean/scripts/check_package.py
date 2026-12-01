#!/usr/bin/env python3
"""Static package parity, not a Lean checker."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
defs = (root / "RootBlob/Defs.lean").read_text()
main = (root / "RootBlob/Main.lean").read_text()
challenge = (root / "palomar/RootBlob/Challenge.lean").read_text()
solution = (root / "palomar/RootBlob/Solution.lean").read_text()
assert challenge.startswith(defs), "Challenge definitions differ from Defs.lean"
config = json.loads((root / "palomar/RootBlob/comparator.json").read_text())
for qualified in config["theorem_names"]:
    name = qualified.split(".")[-1]
    pattern = r"theorem " + re.escape(name) + r"\b.*? := by"
    statements = [re.search(pattern, text, flags=re.S).group(0)
                  for text in (main, challenge, solution)]
    assert statements[0] == statements[1] == statements[2], name
for file in [root / "RootBlob/Defs.lean", root / "RootBlob/Main.lean",
             root / "palomar/RootBlob/Solution.lean"]:
    assert not re.search(r"\b(sorry|admit|axiom)\b", file.read_text()), file
assert len(re.findall(r"\bsorry\b", challenge)) == len(config["theorem_names"])
print(f"Static parity passed for {len(config['theorem_names'])} theorem statements; Lean not compiled.")
