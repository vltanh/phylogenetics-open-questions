#!/usr/bin/env python3
"""Static source/package audit. This does not elaborate Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys
import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/QuotaConsensus'
challenge = PAL / 'Challenge.lean'
solution = PAL / 'Solution.lean'
before = {p: p.read_bytes() for p in [challenge, solution, PAL/'comparator.json']}
subprocess.run([sys.executable, str(LEAN/'scripts/sync_targets.py')], check=True, capture_output=True)
assert all(p.read_bytes() == b for p,b in before.items()), 'Stale Challenge/Solution interface'
for p in LEAN.rglob('*.lean'):
    if '.lake' in p.parts or p == challenge:
        continue
    # Strip comments before looking for admissions and custom axioms.
    s = re.sub(r'/\-.*?\-/', '', p.read_text(), flags=re.S)
    s = re.sub(r'--[^\n]*', '', s)
    assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', s), p
    assert s.startswith('module\n'), p

def headers(path):
    text = path.read_text().split('namespace QuotaConsensusChallenge',1)[1]
    return re.findall(r'^theorem\s+.*? := by', text, re.M | re.S)

assert headers(challenge) == headers(solution)
config = json.loads((PAL/'comparator.json').read_text())
assert len(headers(challenge)) == len(config['theorem_names']) == 7
assert len(re.findall(r'\bsorry\b', challenge.read_text())) == 7
assert 'public import Mathlib' in challenge.read_text()
assert 'import QuotaConsensus' not in challenge.read_text()
metadata = yaml.safe_load((PAL/'formalization.yaml').read_text())
schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
jsonschema.validate(metadata, schema)
assert metadata['status']['sorry_count'] == 0
assert 'uncompiled' in metadata['status']['scope']
assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
assert json.loads((ROOT/'checks/results.json').read_text())['lean_compiled'] is False
print(json.dumps({'matched_targets':7, 'intentional_challenge_holes':7,
                  'proof_library_admissions':0, 'metadata_schema':'v0.4',
                  'lean_compiled':False, 'static_audit':'passed'}))
