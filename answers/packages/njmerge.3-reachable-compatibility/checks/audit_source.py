#!/usr/bin/env python3
"""Structural source/metadata audit. This does not elaborate or kernel-check Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def uncomment(text):
    text = re.sub(r'/\-[\s\S]*?\-/', '', text)
    return re.sub(r'--[^\n]*', '', text)


def main():
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_targets.py'), '--check'], check=True)
    library = list((ROOT/'lean/ReachableNJ').glob('*.lean'))
    solution = ROOT/'lean/palomar/ReachableNJ/Solution.lean'
    for path in library+[solution]:
        text = uncomment(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', text), path
    challenge = ROOT/'lean/palomar/ReachableNJ/Challenge.lean'
    ctext = uncomment(challenge.read_text())
    assert re.findall(r'^(?:public )?import (.*)$', ctext, re.M) == ['Mathlib']
    holes = len(re.findall(r'\bsorry\b', ctext))
    config = json.loads((ROOT/'lean/palomar/ReachableNJ/comparator.json').read_text())
    assert len(config['theorem_names']) == len(set(config['theorem_names'])) == holes > 0
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert config['enable_nanoda'] is True
    audit = (ROOT/'lean/scripts/Audit.lean').read_text()
    imports = re.findall(r'^import all ReachableNJ\.(\w+)$', audit, re.M)
    assert sorted(imports) == sorted(f.stem for f in library+[solution])
    required = next(line for line in audit.splitlines() if 'let required : List Name' in line)
    assert re.findall(r'ReachableNJChallenge\.\w+', required) == config['theorem_names']
    assert 'collectAxioms' in audit and audit.rstrip().endswith('audit_reachable_nj')
    metadata = yaml.safe_load((ROOT/'lean/palomar/ReachableNJ/formalization.yaml').read_text())
    schema = json.loads((ROOT/'checks/v0.4.schema.json').read_text())
    jsonschema.Draft202012Validator(schema).validate(metadata)
    assert {r['lean'] for r in metadata['alignment']['statements']} == set(config['theorem_names'])
    assert 'Comparator' in metadata['review']['notes']
    assert metadata['status']['sorry_count'] == metadata['status']['sorry_in_definitions'] == 0
    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'ReachableNJ'
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    assert any(p['name'] == 'mathlib' and len(p['rev']) == 40 for p in manifest['packages'])
    print('PASS. The source signatures, proof admission check and v0.4 metadata agree.')


if __name__ == '__main__':
    main()
