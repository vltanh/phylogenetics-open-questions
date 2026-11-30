"""Enforce the permitted axiom set after a successful Lean build.

This future validation command is provided but was not executed while
preparing the source-reviewed, uncompiled draft.
"""
from pathlib import Path
import json
import re
import subprocess

root = Path(__file__).resolve().parents[1]
config = json.loads((root / 'lean/palomar/LeafVariance/comparator.json').read_text())
run = subprocess.run(['lake', 'env', 'lean', 'scripts/Audit.lean'],
                     cwd=root / 'lean', text=True, capture_output=True)
print(run.stdout, end='')
if run.returncode:
    raise SystemExit(run.stderr or f'Lean exited {run.returncode}')
allowed = set(config['permitted_axioms'])
seen = 0
for line in run.stdout.splitlines():
    if 'depends on axioms:' in line:
        seen += 1
        match = re.search(r'\[([^\]]*)\]', line)
        if not match:
            raise SystemExit('Unrecognized axiom report: ' + line)
        names = {name.strip() for name in match.group(1).split(',') if name.strip()}
        if names - allowed:
            raise SystemExit('Forbidden axioms: ' + str(names - allowed))
    elif 'does not depend on any axioms' in line:
        seen += 1
if seen != len(config['theorem_names']):
    raise SystemExit(f'Expected {len(config["theorem_names"])} axiom reports, received {seen}')
print(f'PASS: all {seen} targets use only permitted axioms.')
