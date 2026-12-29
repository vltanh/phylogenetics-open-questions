#!/usr/bin/env python3
"""Verify the current measured source snapshot and independent submission surface."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    import yaml
    import jsonschema

    receipt = json.loads((ROOT / 'checks/root-verification.json').read_text())
    fidelity_path = ROOT / 'checks/source-fidelity.json'
    fidelity = json.loads(fidelity_path.read_text())
    assert sha(fidelity_path) == receipt['source_fidelity_sha256']
    for item in fidelity['files']:
        assert sha(ROOT / item['path']) == item['current_sha256'], item['path']
    for name, digest in receipt['current_Lean_sha256'].items():
        assert sha(ROOT / name) == digest, name
    for name, digest in receipt['evidence_sha256'].items():
        assert sha(ROOT / 'checks/integration-evidence' / name) == digest, name
    assert all(row['exit_code'] == 0 for row in receipt['actual_exit_status'])
    assert receipt['original_targets'] == 19
    assert receipt['whole_declarations'] == 402
    assert receipt['con-ron_verified_declarations'] == 16481
    assert fidelity['all_original_headers_byte_identical']
    assert fidelity['original_model_definition_equations_and_pins_preserved']
    assert fidelity['original_paper_math_environments_byte_identical']
    config_path = ROOT / 'lean/palomar/BalancedMoments/comparator.json'
    config = json.loads(config_path.read_text())
    portable = json.loads((ROOT / 'checks/integration-evidence/comparator-all-kernels.json').read_text())
    config.pop('enable_nanoda', None)
    kernels = portable.pop('external_kernels')
    assert config == portable and set(kernels) == {'nanoda', 'con-ron'}
    assert len(config['theorem_names']) == 19
    required = {'BalancedMoments.Defs', 'BalancedMoments.Fibres', 'BalancedMoments.Lengths', 'BalancedMoments.Main', 'BalancedMoments.Solution'}
    actual = re.findall(r'^import all (\S+)$', (ROOT / 'lean/scripts/Audit.lean').read_text(), re.M)
    assert len(actual) == len(required) and set(actual) == required
    metadata_path = config_path.with_name('formalization.yaml')
    schema_path = ROOT / 'lean/palomar/BalancedMoments/v0.4.schema.json'
    assert sha(metadata_path) == receipt['metadata_sha256']
    assert sha(schema_path) == receipt['schema_sha256']
    assert sha(ROOT / 'docs/paper.pdf') == receipt['paper_sha256']
    metadata = yaml.safe_load(metadata_path.read_text())
    jsonschema.validate(metadata, json.loads(schema_path.read_text()))
    assert metadata['status']['sorry_count'] == 0
    assert receipt['catalogue_scope'].startswith('Partial:')
    subprocess.run(['python3', 'lean/scripts/sync_submission.py', '--check'], cwd=ROOT, check=True)
    print('PASS: current source/evidence hashes, original target policy, complete audit inventory, official schema and Partial scope.')


if __name__ == '__main__':
    main()
