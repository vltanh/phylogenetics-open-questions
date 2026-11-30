#!/usr/bin/env python3
"""Audit draft sources and independent interfaces without invoking Lean."""
from pathlib import Path
import json
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parents[1]


def without_comments(text):
    result = []
    i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif depth:
            if text[i] == '\n':
                result.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean comment'
    return ''.join(result)


def main():
    subprocess.run([sys.executable, str(ROOT / 'lean/scripts/sync_palomar.py'),
                    '--check'], check=True)
    library = sorted((ROOT / 'lean/SpectralRecovery').glob('*.lean'))
    solution = ROOT / 'lean/palomar/SpectralRecovery/Solution.lean'
    files = library + [solution]
    forbidden = re.compile(
        r'\b(?:sorry|admit|axiom|native_decide|sorryAx)\b|'
        r'^\s*(?:unsafe|opaque|constant)\b', re.M)
    declarations = 0
    for path in files:
        content = without_comments(path.read_text())
        assert not forbidden.search(content), f'Proof escape in {path}'
        declarations += len(re.findall(r'^\s*(?:theorem|lemma)\s+', content, re.M))
        for mod in re.findall(r'^import (SpectralRecovery\.[A-Za-z0-9_.]+)', content, re.M):
            assert (ROOT / 'lean' / Path(*mod.split('.'))).with_suffix('.lean').exists(), mod

    challenge = (ROOT / 'lean/palomar/SpectralRecovery/Challenge.lean').read_text()
    ch = without_comments(challenge)
    assert re.findall(r'^import (.+)$', ch, re.M) == ['Mathlib']
    shared = without_comments(challenge.split('-- BEGIN SHARED DEFINITIONS', 1)[1]
                              .split('-- END SHARED DEFINITIONS', 1)[0])
    assert not re.search(r'^\s*(?:theorem|lemma)\s+', shared, re.M)
    assert not forbidden.search(shared)

    targets = json.loads((ROOT / 'lean/scripts/targets.json').read_text())
    comparator = json.loads((ROOT / 'lean/palomar/SpectralRecovery/comparator.json').read_text())
    expected = ['SpectralRecoveryChallenge.' + t['name'] for t in targets]
    assert comparator['theorem_names'] == expected
    assert len(set(expected)) == len(expected) == len(targets)
    assert len(re.findall(r'\bsorry\b', ch)) == len(targets)
    assert comparator['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert comparator['definition_names'] == []
    assert comparator['enable_nanoda'] is True

    import yaml
    import jsonschema
    metadata = yaml.safe_load((ROOT / 'lean/palomar/SpectralRecovery/formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert [x['lean'] for x in metadata['alignment']['statements']] == expected
    assert [x['declaration'] for x in metadata['status']['main_results']] == [
        t['namespace'] + '.' + t['name'] for t in targets]
    assert metadata['status']['sorry_count'] == 0
    assert metadata['status']['sorry_in_definitions'] == 0
    assert all(x['note'].endswith('not compiled or kernel-verified.')
               for x in metadata['alignment']['statements'])

    manifest = json.loads((ROOT / 'lean/lake-manifest.json').read_text())
    assert manifest['name'] == 'SpectralRecovery'
    assert all(re.fullmatch('[0-9a-f]{40}', p['rev']) for p in manifest['packages'])
    mathlib = next(p for p in manifest['packages'] if p['name'] == 'mathlib')
    assert mathlib['rev'] == '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
    assert mathlib['inputRev'] == 'v4.37.0-rc1'
    assert (ROOT / 'lean/lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    lake = tomllib.loads((ROOT / 'lean/lakefile.toml').read_text())
    assert lake['name'] == 'SpectralRecovery'
    assert lake['require'][0]['rev'] == mathlib['inputRev']
    assert lake['lean_lib'][1]['roots'] == ['SpectralRecovery.Challenge', 'SpectralRecovery.Solution']

    print(json.dumps({
        'proof_files_audited': len(files),
        'library_proof_declarations': declarations - len(targets),
        'independent_matching_targets': len(targets),
        'intentional_challenge_holes': len(targets),
        'metadata_schema': 'official v0.4',
        'pinned_dependencies': len(manifest['packages']),
        'Lean_compilation': 'not performed'
    }, indent=2))


if __name__ == '__main__':
    main()
