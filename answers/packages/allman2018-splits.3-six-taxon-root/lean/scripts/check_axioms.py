#!/usr/bin/env python3
"""Run Lean's declaration-dependency audit and reject nonstandard axioms."""
from pathlib import Path
import re
import subprocess
import sys
ROOT = Path(__file__).resolve().parents[1]
result = subprocess.run(['lake', 'env', 'lean', '-j1', 'scripts/Audit.lean'], cwd=ROOT,
                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
print(result.stdout, end='')
if result.returncode:
    raise SystemExit(result.returncode)
allowed = {'propext', 'Quot.sound', 'Classical.choice'}
reports = re.findall(r'depends on axioms:\s*\[([^]]*)\]', result.stdout)
free = result.stdout.count('does not depend on any axioms')
if len(reports) + free != 31:
    raise SystemExit(f'Expected 31 declaration reports; found {len(reports) + free}.')
for report in reports:
    axioms = {value.strip() for value in report.split(',') if value.strip()}
    unexpected = axioms - allowed
    if unexpected:
        raise SystemExit('Unexpected axioms: ' + ', '.join(sorted(unexpected)))
print('Axiom audit passed: all 31 declarations use only permitted standard axioms.')
