#!/usr/bin/env python3
"""Structural source audit only; deliberately does not invoke Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / "lean/scripts/sync_challenge_defs.py"), "--check"], check=True)
for path in (ROOT / "lean").rglob("*.lean"):
    source = path.read_text()
    # Remove comments before looking for proof-admission tokens.
    source = re.sub(r"/-[\s\S]*?-/", "", source)
    source = re.sub(r"--[^\n]*", "", source)
    if path.name != "Challenge.lean":
        assert not re.search(r"\b(sorry|admit|axiom|native_decide)\b", source), path
solution = (ROOT / "lean/palomar/QDSInformation/Solution.lean").read_text()
assert not re.search(r"^import .*Challenge", solution, re.M)
challenge = (ROOT / "lean/palomar/QDSInformation/Challenge.lean").read_text()
assert re.findall(r"^import (.+)$", challenge, re.M) == ["Mathlib"]
config = json.loads((ROOT / "lean/palomar/QDSInformation/comparator.json").read_text())
assert len(re.findall(r"^theorem ", challenge, re.M)) == len(config["theorem_names"])
print(f"PASS: {len(config['theorem_names'])} targets; admissions only in Challenge; compilation pending")
