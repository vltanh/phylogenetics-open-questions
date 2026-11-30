#!/usr/bin/env python3
"""Static checks only; this does not compile or kernel-check Lean."""
import json
from pathlib import Path
import re
import subprocess
import sys

import jsonschema
import yaml

ROOT=Path(__file__).resolve().parents[1]
subprocess.run([sys.executable,str(ROOT/"lean/scripts/sync_challenge.py"),"--check"],check=True)
solution=ROOT/"lean/palomar/UstarQuintet/Solution.lean"
files=list((ROOT/"lean/UstarQuintet").glob("*.lean"))+[solution]
for path in files:
    # Strip comments before scanning tokens.
    text=path.read_text()
    text=re.sub(r"/-[\s\S]*?-/","",text)
    text=re.sub(r"--[^\n]*","",text)
    assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b",text),path
assert "import UstarQuintet.Challenge" not in solution.read_text()
folder=ROOT/"lean/palomar/UstarQuintet"
metadata=yaml.safe_load((folder/"formalization.yaml").read_text())
schema=json.loads((ROOT/"checks/formalization-v0.4.schema.json").read_text())
jsonschema.validate(metadata,schema)
config=json.loads((folder/"comparator.json").read_text())
assert len(config["theorem_names"])==19
assert (folder/"Challenge.lean").read_text().count("  sorry\n")==19
print("Static proof-hole/import checks and official v0.4 schema validation passed.")
print("No Lean elaboration, kernel verification, Comparator or axiom audit was run.")
