#!/usr/bin/env python3
"""Check source synchronization, admissions, metadata and dependency pins.

This deliberately does not invoke Lean or the Palomar Comparator.
"""
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i): depth += 1; i += 2
            elif text.startswith('-/', i): depth -= 1; i += 2
            else: i += 1
        elif string:
            if text[i] == '\\': i += 2
            elif text[i] == '"': string = False; i += 1
            else: i += 1
        elif text.startswith('/-', i): depth = 1; i += 2
        elif text.startswith('--', i):
            stop = text.find('\n', i)
            i = len(text) if stop < 0 else stop
        elif text[i] == '"': string = True; i += 1
        else: out.append(text[i]); i += 1
    assert not depth and not string, 'Unclosed Lean comment/string'
    return ''.join(out)


def main():
    script = ROOT / 'lean/scripts/generate_submission.py'
    subprocess.run([sys.executable, str(script), '--check'], check=True)
    generator = runpy.run_path(str(script))
    targets = generator['TARGETS']
    palomar = ROOT / 'lean/palomar/SequenceRebirth'
    files = list((ROOT / 'lean/SequenceRebirth').glob('*.lean')) + [palomar / 'Solution.lean']
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    for path in files:
        match = forbidden.search(strip_comments(path.read_text()))
        assert match is None, f'Forbidden proof token in {path}: {match}'
    challenge = strip_comments((palomar / 'Challenge.lean').read_text())
    config = json.loads((palomar / 'comparator.json').read_text())
    expected = ['SequenceRebirthChallenge.' + target[1] for target in targets]
    assert config['theorem_names'] == expected
    assert len(re.findall(r'\bsorry\b', challenge)) == len(targets)
    assert len(set(expected)) == len(expected)
    assert config['definition_names'] == [], 'Concrete definitions must not be exempted as holes'
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert re.findall(r'^import (.+)$', challenge, re.M) == ['Mathlib']
    inventory = json.loads((palomar / 'definitions.json').read_text())
    definitions = generator['canonical_definitions']()
    assert inventory['source_sha256'] == hashlib.sha256(definitions.encode()).hexdigest()
    names = {item['name'] for item in inventory['declarations']}
    assert len(names) == len(inventory['declarations'])
    assert {'SequenceRebirth.wordSum', 'SequenceRebirth.subselections',
            'SequenceRebirth.subseqScore', 'SequenceRebirth.iidDeletionIncoming',
            'SequenceRebirth.binomialLength', 'SequenceRebirth.prescribedHazard',
            'SequenceRebirth.noRebirthKernel', 'SequenceRebirth.rebirthKernel',
            'SequenceRebirth.finiteWordAverage'} <= names
    assert not forbidden.search(strip_comments(definitions))
    metadata = yaml.safe_load((palomar / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    statements = metadata['alignment']['statements']
    assert [item['lean'] for item in statements] == expected
    assert all(item['status'] == 'proof-draft' for item in statements)
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'SequenceRebirth'
    mathlib = next(item for item in manifest['packages'] if item['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Passed source/admission/schema/pin checks: {len(files)} proof files, '
          f'{len(targets)} targets, {len(names)} concrete definitions. Lean was not run.')


if __name__ == '__main__':
    main()
