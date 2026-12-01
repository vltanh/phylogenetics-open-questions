#!/usr/bin/env python3
"""Validate submission metadata and exact declaration coverage; never run Lean."""
from pathlib import Path
import json, subprocess, sys
import jsonschema, yaml

ROOT = Path(__file__).resolve().parents[1]
subprocess.run([sys.executable, str(ROOT/'checks/generate_submission.py'), '--check'], check=True)
dest = ROOT/'lean/palomar/VistalDegree'
data = yaml.safe_load((dest/'formalization.yaml').read_text())
schema = json.loads((ROOT/'checks/formalization.schema.json').read_text())
jsonschema.validate(data, schema)
targets = json.loads((ROOT/'checks/targets.json').read_text())
names = [t['name'] for t in targets]
assert [s['lean'] for s in data['alignment']['statements']] == names
assert all(s['status'] == 'verified-by-comparator' for s in data['alignment']['statements'])
comp = json.loads((dest/'comparator.json').read_text())
assert comp['theorem_names'] == names
assert comp['challenge_module'] == 'VistalDegree.Challenge'
assert comp['solution_module'] == 'VistalDegree.Solution'
assert comp['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
assert data['status']['sorry_count'] == data['status']['sorry_in_definitions'] == 0
assert 'Claimed' in data['status']['scope'] and data['review']['status'] == 'agent-reviewed'
assert data['alignment']['namespace'] == 'VistalDegreeChallenge'
question = json.loads((ROOT/'docs/question.json').read_text())
assert question['id'] == 'miller2015.1'
assert 'arbitrarily high degree' in question['question']
print(f'v0.4 metadata, original question and all {len(names)} exact targets pass.')
