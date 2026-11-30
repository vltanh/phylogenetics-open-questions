"""Enforce the permitted-axiom set after a successful Lean build.

This is a future validation command. It was not executed when preparing the
source-reviewed uncompiled draft.
"""
import json, re, subprocess
from pathlib import Path
root = Path(__file__).resolve().parents[1]
config = json.loads((root/'lean/palomar/LeastSymmetry/comparator.json').read_text())
run = subprocess.run(['lake','env','lean','scripts/Audit.lean'],cwd=root/'lean',text=True,capture_output=True)
print(run.stdout,end='')
if run.returncode:
    raise SystemExit(run.stderr or f'Lean exited {run.returncode}')
allowed=set(config['permitted_axioms']);seen=0
for line in run.stdout.splitlines():
    if 'depends on axioms:' in line:
        seen+=1
        match=re.search(r'\[([^\]]*)\]',line)
        if not match:raise SystemExit('Unrecognized axiom report: '+line)
        names={x.strip() for x in match.group(1).split(',') if x.strip()}
        if names-allowed:raise SystemExit('Forbidden axioms: '+str(names-allowed))
    elif 'does not depend on any axioms' in line:
        seen+=1
if seen!=len(config['theorem_names']):
    raise SystemExit(f'Expected {len(config["theorem_names"])} axiom reports, received {seen}')
print(f'PASS: all {seen} target declarations use only permitted axioms.')
