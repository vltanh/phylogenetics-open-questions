#!/usr/bin/env python3
"""Static definition/statement fidelity check; this does not compile Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/CommonOutgroup'
defs = (LEAN / 'CommonOutgroup/Defs.lean').read_text()
independent = defs.replace('namespace CommonOutgroup', 'namespace CommonOutgroupChallenge').replace(
    'end CommonOutgroup', 'end CommonOutgroupChallenge')
challenge = (PAL / 'Challenge.lean').read_text()
solution = (PAL / 'Solution.lean').read_text()
assert challenge.startswith(independent)
assert solution.startswith(independent.replace('import Mathlib', 'import CommonOutgroup.Main', 1))
assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
assert 'import CommonOutgroup.Challenge' not in solution

def headers(text):
    return {m.group(1): re.sub(r'\s+', ' ', m.group(2)).strip()
            for m in re.finditer(r'^theorem\s+(\w+)\b([\s\S]*?)\s:=', text, re.M)}

ch, sol = headers(challenge), headers(solution)
assert ch == sol, 'Challenge/Solution statements differ'
config = json.loads((PAL / 'comparator.json').read_text())
metadata = json.loads((PAL / 'formalization.yaml').read_text())
targets = config['theorem_names']
assert targets == ['CommonOutgroupChallenge.' + n for n in ch]
assert targets == [r['lean'] for r in metadata['alignment']['statements']]
for path in list((LEAN / 'CommonOutgroup').glob('*.lean')) + [PAL / 'Solution.lean']:
    source = path.read_text()
    # Ignore comments, then reject trust-extending declarations and proof holes.
    source = re.sub(r'/\-[\s\S]*?\-/', '', source)
    source = re.sub(r'--[^\n]*', '', source)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', source), path
assert len(re.findall(r'\bsorry\b', challenge)) == len(targets)
assert all(r['status'] == 'kernel-verified' for r in metadata['alignment']['statements'])
print(json.dumps({'status': 'passed', 'targets': len(targets),
                  'definition_copy': 'exact', 'statement_headers': 'exact',
                  'recorded_formal_status': 'kernel-verified'}, indent=2))
