#!/usr/bin/env python3
"""Static synchronization/schema checks. This never invokes Lean."""
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def strip_comments(text):
    out, i, depth, string = [], 0, 0, False
    while i < len(text):
        if depth:
            if text.startswith('/-', i):
                depth += 1; i += 2
            elif text.startswith('-/', i):
                depth -= 1; i += 2
            else:
                i += 1
        elif string:
            if text[i] == '\\':
                i += 2
            elif text[i] == '"':
                string = False; i += 1
            else:
                i += 1
        elif text.startswith('/-', i):
            depth = 1; i += 2
        elif text.startswith('--', i):
            stop = text.find('\n', i)
            i = len(text) if stop < 0 else stop
        elif text[i] == '"':
            string = True; i += 1
        else:
            out.append(text[i]); i += 1
    if depth or string:
        raise AssertionError('unclosed Lean comment or string')
    return ''.join(out)


def main():
    generator = ROOT / 'lean/scripts/generate_submission.py'
    subprocess.run([sys.executable, str(generator), '--check'], check=True)
    spec = importlib.util.spec_from_file_location('generator', generator)
    gen = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gen)
    packet = ROOT / 'lean/palomar/TrivialAlignment'
    proof_files = list((ROOT / 'lean/TrivialAlignment').glob('*.lean')) + [packet / 'Solution.lean']
    forbidden = re.compile(r'\b(sorry|admit|axiom|unsafe|native_decide)\b')
    for path in proof_files:
        match = forbidden.search(strip_comments(path.read_text()))
        if match:
            raise AssertionError(f'forbidden proof token {match[0]} in {path}')
    challenge = strip_comments((packet / 'Challenge.lean').read_text())
    config = json.loads((packet / 'comparator.json').read_text())
    assert len(re.findall(r'\bsorry\b', challenge)) == len(config['theorem_names']) == 40
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert config['definition_names'] == [], 'ordinary definitions must not become holes'
    assert 'import TrivialAlignment' not in challenge
    inventory = json.loads((packet / 'definitions.json').read_text())
    canonical = gen.canonical_definitions()
    assert inventory['source_sha256'] == hashlib.sha256(canonical.encode()).hexdigest()
    names = {item['name'] for item in inventory['declarations']}
    assert len(names) == len(inventory['declarations'])
    assert {'TrivialAlignment.partitionMass', 'TrivialAlignment.greedyAlignment',
            'TrivialAlignment.forestLikelihoodFrom', 'TrivialAlignment.indexedColumns',
            'TrivialAlignment.BestCommon', 'TrivialAlignment.removeGapColumns'} <= names
    metadata = yaml.safe_load((packet / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert len(metadata['alignment']['statements']) == 40
    assert [s['lean'] for s in metadata['alignment']['statements']] == config['theorem_names']
    assert all(s['status'] == 'verified' for s in metadata['alignment']['statements'])
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'TrivialAlignment'
    assert next(p for p in manifest['packages'] if p['name'] == 'mathlib')['rev'] == \
        '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    print(f'Passed source/placeholder, official schema and dependency checks: {len(proof_files)} files, 40 targets. This static check does not invoke Lean; VERIFICATION.md records the completed runtime checks.')


if __name__ == '__main__':
    main()
