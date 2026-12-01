#!/usr/bin/env python3
"""Static source/interface/schema audit. Does not invoke Lean or Comparator."""
from pathlib import Path
import hashlib
import importlib.util
import json
import re
import subprocess

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def without_comments(text):
    """Remove nested Lean block comments and line comments for admission scanning."""
    out, pos, depth = [], 0, 0
    while pos < len(text):
        if text.startswith('/-', pos):
            depth += 1
            pos += 2
        elif depth and text.startswith('-/', pos):
            depth -= 1
            pos += 2
        elif not depth and text.startswith('--', pos):
            end = text.find('\n', pos)
            pos = len(text) if end == -1 else end
        else:
            if not depth:
                out.append(text[pos])
            pos += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def main():
    spec = importlib.util.spec_from_file_location('sync_interfaces', ROOT/'lean/scripts/sync_interfaces.py')
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.make().items():
        assert path.read_text() == expected, f'Stale independent interface: {path}'

    lean_files = sorted((ROOT/'lean/BalancedDeletion').glob('*.lean'))
    solution = ROOT/'lean/palomar/BalancedDeletion/Solution.lean'
    for path in lean_files+[solution]:
        code = without_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b', code), path
        assert not re.search(r'(?m)^\s*(?:private\s+)?axiom\b', code), path
    challenge = ROOT/'lean/palomar/BalancedDeletion/Challenge.lean'
    challenge_code = without_comments(challenge.read_text())
    assert len(re.findall(r'\bsorry\b', challenge_code)) == len(sync.TARGETS) == 22
    assert 'public import Mathlib' in challenge_code
    assert not re.search(r'^.*import .*BalancedDeletion', challenge_code, re.M)
    assert len(sync.DEFINITIONS) == 18

    schema = ROOT/'checks/formalization-v0.4.schema.json'
    schema_source = json.loads((ROOT/'checks/schema-source.json').read_text())
    assert digest(schema) == schema_source['sha256']
    metadata_path = ROOT/'lean/palomar/BalancedDeletion/formalization.yaml'
    metadata = yaml.safe_load(metadata_path.read_text())
    jsonschema.Draft7Validator(json.loads(schema.read_text())).validate(metadata)
    assert metadata['version'] == 'v0.4'
    assert metadata['status']['sorry_count'] == 0
    assert len(metadata['alignment']['statements']) == len(sync.TARGETS)
    assert {x['lean'] for x in metadata['alignment']['statements']} == {
        'BalancedDeletionChallenge.'+name for _, name, _ in sync.TARGETS}

    manifest = json.loads((ROOT/'lean/lake-manifest.json').read_text())
    assert all(re.fullmatch(r'[0-9a-f]{40}', p['rev']) for p in manifest['packages'])
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['inputRev'] == 'v4.37.0-rc1'
    assert (ROOT/'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    pdfinfo = subprocess.check_output(['pdfinfo', str(ROOT/'docs/paper.pdf')], text=True)
    assert re.search(r'^Pages:\s+5$', pdfinfo, re.M), pdfinfo
    log = ROOT/'docs/paper.log'
    if log.exists():
        assert not re.search(r'Overfull|undefined references|Citation .* undefined', log.read_text())
    arithmetic = json.loads((ROOT/'checks/verification.json').read_text())
    assert arithmetic['status'] == 'passed'

    tracked_sources = lean_files+[solution, challenge, metadata_path, ROOT/'docs/paper.tex']
    report = {
        'status': 'passed',
        'kind': 'Static source, schema, interface and artifact audit; no Lean execution',
        'proof_library_files': len(lean_files),
        'proof_source_admissions': 0,
        'proof_source_custom_axioms': 0,
        'challenge_intentional_holes': 22,
        'identical_target_headers': 22,
        'identical_shared_definitions': 18,
        'official_metadata_schema': 'v0.4',
        'official_metadata_schema_sha256': digest(schema),
        'pinned_dependencies': len(manifest['packages']),
        'mathlib_commit': mathlib['rev'],
        'pdf_pages': 5,
        'pdf_sha256': digest(ROOT/'docs/paper.pdf'),
        'pdf_visual_review': 'All five rendered pages inspected by the writing agent',
        'lean_compiled': False,
        'kernel_checked': False,
        'comparator_run': False,
        'nanoda_run': False,
        'externally_submitted': False,
        'source_sha256': {str(p.relative_to(ROOT)): digest(p) for p in tracked_sources},
    }
    (ROOT/'checks/package-audit.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'source_sha256'}, indent=2))


if __name__ == '__main__':
    main()
