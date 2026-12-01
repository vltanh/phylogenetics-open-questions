#!/usr/bin/env python3
"""Static source/schema audit only. Does not run Lean or establish kernel acceptance."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PAL = LEAN / 'palomar/PairCertificates'


def main():
    subprocess.run([sys.executable, str(LEAN / 'scripts/sync_palomar.py'), '--check'], check=True)
    solution = PAL / 'Solution.lean'
    files = list((LEAN / 'PairCertificates').glob('*.lean')) + [solution]
    # Comments are removed before lexical admission checks.
    for path in files:
        text = re.sub(r'/\*.*?\*/', '', path.read_text(), flags=re.S)
        text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', text), path
        assert not re.search(r'\b(native_decide|run_tac|implemented_by|extern)\b', text), path
    for name in ['Challenge', 'Solution']:
        imports = re.findall(r'^import\s+(.*)$', (PAL / f'{name}.lean').read_text(), flags=re.M)
        assert imports == ['Mathlib'], (name, imports)
    config = json.loads((PAL / 'comparator.json').read_text())
    assert len(re.findall(r'^  sorry$', (PAL / 'Challenge.lean').read_text(), flags=re.M)) == len(config['theorem_names'])
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    assert manifest['name'] == 'PairCertificates'
    packages = manifest['packages']
    assert all(re.fullmatch(r'[0-9a-f]{40}', p['rev']) for p in packages)
    assert next(p for p in packages if p['name'] == 'mathlib')['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    import jsonschema
    import yaml
    metadata = yaml.safe_load((PAL / 'formalization.yaml').read_text())
    schema = json.loads((PAL / 'formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    assert metadata['review']['status'] == 'agent-reviewed, uncompiled'
    expected = set(config['theorem_names'])
    actual = {s['lean'] for s in metadata['alignment']['statements']}
    assert actual == expected, (actual ^ expected)
    print(f'PASS static audit: {len(files)} proof files, {len(expected)} targets, '
          f'{len(packages)} pinned dependencies; official v0.4 metadata valid.')
    print('Lean elaboration, kernel verification, axiom printing, Comparator and NanoDa NOT run.')


if __name__ == '__main__':
    main()
