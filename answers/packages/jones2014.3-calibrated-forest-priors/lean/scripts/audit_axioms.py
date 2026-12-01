#!/usr/bin/env python3
"""Future enforcing axiom audit. Not executed during source-only preparation."""

from pathlib import Path
import json
import re
import subprocess
import sys

base = Path(__file__).resolve().parents[1]
config = json.loads((base / "palomar/ForestPrior/comparator.json").read_text())
allowed = set(config["permitted_axioms"])
expected = {name.replace("ForestPriorChallenge.", "ForestPrior.")
            for name in config["theorem_names"]}
result = subprocess.run(["lake", "env", "lean", "scripts/Audit.lean"], cwd=base,
                        text=True, capture_output=True)
output = result.stdout + result.stderr
print(output, end="")
if result.returncode:
    raise SystemExit(result.returncode)
seen = set()
for name, body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output):
    seen.add(name)
    used = set(re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", body))
    if used - allowed:
        sys.exit(f"UNPERMITTED AXIOMS: {name}: {sorted(used - allowed)}")
for name in re.findall(r"'([^']+)' does not depend on any axioms", output):
    seen.add(name)
if expected - seen:
    sys.exit(f"MISSING AUDIT OUTPUT: {sorted(expected - seen)}")
print(f"PASS: enforced permitted axiom set for {len(expected)} targets")
