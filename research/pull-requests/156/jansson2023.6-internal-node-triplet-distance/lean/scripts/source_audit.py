#!/usr/bin/env python3
"""Static source/interface checks; not an elaboration or kernel audit."""
from pathlib import Path
import json
import re
import subprocess
import sys

import jsonschema
import yaml

LEAN = Path(__file__).resolve().parents[1]
ROOT = LEAN.parent
PAL = LEAN / 'palomar/TripletDistance'


def code_only(text):
    out = []; i = 0; depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1; i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1; i += 2
        elif depth:
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i]); i += 1
    assert depth == 0, 'Unclosed comment'
    return ''.join(out)


def audit():
    subprocess.run([sys.executable, str(LEAN/'scripts/sync_palomar.py'), '--check'], check=True)
    metadata = yaml.safe_load((PAL/'formalization.yaml').read_text())
    schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    cfg = json.loads((PAL/'comparator.json').read_text())
    challenge = code_only((PAL/'Challenge.lean').read_text())
    solution = code_only((PAL/'Solution.lean').read_text())
    library = '\n'.join(code_only(p.read_text()) for p in (LEAN/'TripletDistance').glob('*.lean'))
    for text in [solution, library]:
        assert not re.search(r'\b(sorry|admit|axiom|native_decide)\b', text)
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    assert re.findall(r'^import (.+)$', solution, re.M) == ['Mathlib']
    assert len(re.findall(r'\bsorry\b', challenge)) == len(cfg['theorem_names'])
    assert set(cfg['theorem_names']) == {x['lean'] for x in metadata['alignment']['statements']}
    for name in cfg['theorem_names']:
        short = name.rsplit('.', 1)[1]
        assert re.search(r'^theorem '+short+r'\b', challenge, re.M)
        assert re.search(r'^theorem '+short+r'\b', solution, re.M)
    assert cfg['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert cfg['enable_nanoda'] is True
    assert (LEAN/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((LEAN/'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    report = {'schema_v0_4': 'PASS', 'copied_definitions_and_proofs': 'PASS',
              'aligned_targets': len(cfg['theorem_names']), 'source_proof_holes': 0,
              'custom_axiom_declarations': 0, 'intentional_challenge_holes': len(cfg['theorem_names']),
              'lean_compiled': False, 'kernel_axiom_audit': 'NOT RUN',
              'palomar_comparator': 'NOT RUN', 'nanoda': 'NOT RUN'}
    print(json.dumps(report, indent=2))
    return report


if __name__ == '__main__':
    audit()
