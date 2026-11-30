#!/usr/bin/env python3
"""Static package checks only: this does not invoke Lean or claim kernel verification."""
from pathlib import Path
import importlib.util
import json
import re
import tomllib
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PALOMAR = LEAN / 'palomar/GorensteinGluing'


def code_only(source):
    """Remove nested Lean block comments, line comments, and string literals."""
    out = []
    i = depth = 0
    while i < len(source):
        if depth:
            if source.startswith('/-', i):
                depth += 1
                i += 2
            elif source.startswith('-/', i):
                depth -= 1
                i += 2
            else:
                if source[i] == '\n': out.append('\n')
                i += 1
        elif source.startswith('/-', i):
            depth = 1
            out.append(' ')
            i += 2
        elif source.startswith('--', i):
            end = source.find('\n', i)
            i = len(source) if end == -1 else end
        elif source[i] == '"':
            out.append(' ')
            i += 1
            while i < len(source):
                if source[i] == '\\':
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
        else:
            out.append(source[i])
            i += 1
    assert depth == 0, 'Unterminated Lean block comment'
    return ''.join(out)


def main():
    spec = importlib.util.spec_from_file_location('sync_interfaces', LEAN / 'scripts/sync_interfaces.py')
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    generated, mapping = sync.generate()
    for path, expected in generated.items():
        assert (LEAN / path).read_text() == expected, f'Generated interface differs: {path}'

    challenge = code_only((PALOMAR / 'Challenge.lean').read_text())
    solution = code_only((PALOMAR / 'Solution.lean').read_text())
    assert len(mapping) == 42
    assert len(re.findall(r'\bsorry\b', challenge)) == 42
    assert not re.search(r'\b(?:admit|axiom|unsafe|native_decide)\b', challenge)
    for path in [*sorted((LEAN / 'GorensteinGluing').glob('*.lean')), PALOMAR / 'Solution.lean']:
        code = code_only(path.read_text())
        assert not re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', code), path
    for code in (challenge, solution):
        assert re.findall(r'^import\s+(\S+)\s*$', code, re.M) == ['Mathlib']
    assert 'import GorensteinGluing.Challenge' not in solution

    config = json.loads((PALOMAR / 'comparator.json').read_text())
    assert config['theorem_names'] == [m['target'] for m in mapping]
    assert len(set(config['theorem_names'])) == 42
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert config['definition_names'] == []
    assert config['enable_nanoda'] is True
    metadata = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.Draft202012Validator(schema).validate(metadata)
    assert metadata['alignment']['targets'] == config['theorem_names']
    assert metadata['status']['sorry_count'] == 0
    assert metadata['status']['sorry_in_definitions'] == 0
    assert 'uncompiled' in metadata['review']['status']

    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    project = tomllib.loads((LEAN / 'lakefile.toml').read_text())
    assert project['require'][0]['rev'] == 'v4.37.0-rc1'
    assert project['leanOptions']['autoImplicit'] is False
    manifest = json.loads((LEAN / 'lake-manifest.json').read_text())
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert all(re.fullmatch('[a-f0-9]{40}', p['rev']) for p in manifest['packages'])
    assert (ROOT / 'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    assert (ROOT / 'docs/SELECTION_AUDIT.md').is_file()
    for path in ('hilbert-certificate.json', 'parity-certificate.json'):
        json.loads((ROOT / 'checks' / path).read_text())

    report = {
        'targets': len(mapping),
        'challenge_holes': 42,
        'proof_library_and_solution_admissions': 0,
        'custom_axiom_declarations': 0,
        'interfaces': 'exact regenerated match',
        'independent_entrypoint_imports': ['Mathlib'],
        'metadata_schema': 'official formalization v0.4',
        'metadata_schema_validation': 'passed',
        'lean_toolchain': 'leanprover/lean4:v4.37.0-rc1',
        'mathlib_revision': mathlib['rev'],
        'formal_status': 'source-reviewed, uncompiled',
        'lean_kernel_executed': False,
        'comparator_executed': False,
        'nanoda_executed': False,
        'runtime_axiom_audit_executed': False,
        'archive_integrity': 'see submission/MANIFEST.sha256 and SHA256SUMS',
    }
    (ROOT / 'checks/package-certificate.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
