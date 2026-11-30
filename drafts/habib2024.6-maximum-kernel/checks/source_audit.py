#!/usr/bin/env python3
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_challenge_defs.py'), '--check'], check=True)
files = list((ROOT / 'lean/MaximumKernel').glob('*.lean'))
files += [ROOT / 'lean/palomar/MaximumKernel/Solution.lean']
for path in files:
    text = path.read_text()
    assert not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b', text), path
    assert not re.search(r'^\s*(?:unsafe\s+)?axiom\b', text, re.M), path
    assert not re.search(r'^\s*import .*Challenge', text, re.M), path
challenge = ROOT / 'lean/palomar/MaximumKernel/Challenge.lean'
assert re.findall(r'^import (.+)$', challenge.read_text(), re.M) == ['Mathlib']
config = json.loads((ROOT / 'lean/palomar/MaximumKernel/comparator.json').read_text())
assert challenge.read_text().count('  sorry\n') == len(config['theorem_names'])
print(f'Source audit passed: {len(files)} proof files; only intentional Challenge holes.')
