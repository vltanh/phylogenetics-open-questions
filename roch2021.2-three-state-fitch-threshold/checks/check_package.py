#!/usr/bin/env python3
"""Check source/schema/archive consistency without compiling Lean."""
import hashlib
import io
import json
import subprocess
import sys
import zipfile

import jsonschema
import yaml

from make_submission import ROOT, source_payloads, manifest_bytes, archive_bytes


def main():
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_tube_data.py'), '--check'], check=True)
    subprocess.run([sys.executable, str(ROOT/'lean/scripts/sync_submission.py'), '--check'], check=True)
    schema = json.loads((ROOT/'checks/formalization-v0.4.schema.json').read_text())
    metadata = yaml.safe_load((ROOT/'lean/palomar/ThreeStateFitch/formalization.yaml').read_text())
    jsonschema.validators.validator_for(schema).check_schema(schema)
    jsonschema.validate(metadata, schema)
    assert metadata['version'] == 'v0.4'
    assert metadata['status']['sorry_count'] == 0
    targets = json.loads((ROOT/'lean/scripts/target-map.json').read_text())
    comparator = json.loads((ROOT/'lean/palomar/ThreeStateFitch/comparator.json').read_text())
    assert len(targets) == len(comparator['theorem_names']) == metadata['alignment']['target_count'] == 26
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    lock = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    mathlib = next(p for p in lock['packages'] if p['name'] == 'mathlib')
    assert mathlib['inputRev'] == 'v4.37.0-rc1'
    assert len(mathlib['rev']) == 40
    results = json.loads((ROOT/'checks/results.json').read_text())
    assert results['status'] == 'passed' and results['lean_compiled'] is False
    tube=json.loads((ROOT/'checks/tube_results.json').read_text())
    assert tube['status']=='passed' and tube['frames']==117 and tube['coordinate_transition_bounds']==468
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')

    payloads = source_payloads()
    manifest = manifest_bytes(payloads)
    assert (ROOT/'checks/artifact_manifest.json').read_bytes() == manifest, 'Stale manifest; rebuild archive.'
    actual = (ROOT/'submission.zip').read_bytes()
    assert actual == archive_bytes(payloads, manifest), 'Archive differs from deterministic source build.'
    digest = hashlib.sha256(actual).hexdigest()
    assert (ROOT/'submission.sha256').read_text() == digest + '  submission.zip\n', 'SHA-256 mismatch.'
    with zipfile.ZipFile(io.BytesIO(actual)) as archive:
        assert archive.testzip() is None
        expected = dict(payloads)
        expected['checks/artifact_manifest.json'] = manifest
        assert set(archive.namelist()) == {ROOT.name + '/' + p for p in expected}
        for name, body in expected.items():
            assert archive.read(ROOT.name + '/' + name) == body, name
    print('PASS: official v0.4 schema, 26 synchronized targets, dependency pins, manifest, deterministic archive, SHA-256.')
    print('Lean compilation, kernel replay, axiom audit, Comparator and NanoDa remain unexecuted.')


if __name__ == '__main__':
    main()
