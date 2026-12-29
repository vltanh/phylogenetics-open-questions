#!/usr/bin/env python3
"""Source/metadata checks only: this script does not invoke Lean or its kernel."""
from pathlib import Path
import json
import re
import sys


BASE = Path(__file__).resolve().parents[1]
LEAN = BASE / 'lean'
PALOMAR = LEAN / 'palomar' / 'PPMSubset'


def strip_comments(text):
    """Strip nested Lean block comments and line comments for token auditing."""
    result = []
    i = depth = 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            i += 2
        elif not depth and text.startswith('--', i):
            j = text.find('\n', i)
            i = len(text) if j < 0 else j
        else:
            if not depth:
                result.append(text[i])
            i += 1
    assert depth == 0, 'Unterminated block comment'
    return ''.join(result)


def signatures(text):
    return {m.group(1): re.sub(r'\s+', ' ', m.group(2)).strip()
            for m in re.finditer(r'\btheorem\s+(\w+)\b([\s\S]*?)\s*:=', strip_comments(text))}


def main():
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    config = json.loads((PALOMAR / 'comparator.json').read_text())
    cs, ss = signatures(challenge), signatures(solution)
    assert cs == ss, 'Challenge and Solution statement mismatch'
    assert set(config['theorem_names']) == {'PPMSubsetChallenge.' + n for n in cs}
    assert config['definition_names'] == []
    assert config['enable_nanoda'] is True
    assert set(config['permitted_axioms']) == {'propext', 'Quot.sound', 'Classical.choice'}
    assert re.findall(r'^import\s+(.+)$', challenge, re.M) == ['PPMSubset.Defs', 'PPMSubset.CyclicTransportDefs', 'PPMSubset.ProfileDefs']
    assert re.findall(r'^import\s+(.+)$', (LEAN / 'PPMSubset/Defs.lean').read_text(), re.M) == ['Mathlib']
    assert 'import PPMSubset.Challenge' not in solution
    assert (LEAN / 'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    assert 'autoImplicit = false' in (LEAN / 'lakefile.toml').read_text()
    assert 'v4.37.0-rc1' in (LEAN / 'lakefile.toml').read_text()
    assert json.loads((LEAN / 'lake-manifest.json').read_text())['name'] == 'PPMSubset'
    development = sorted((LEAN / 'PPMSubset').glob('*.lean'))
    development += [PALOMAR / 'Solution.lean']
    forbidden = re.compile(r'\b(?:sorry|admit|sorryAx|axiom)\b')
    for p in development:
        assert not forbidden.search(strip_comments(p.read_text())), f'Proof hole or axiom in {p}'
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(cs)
    source_sigs = {}
    for p in development[:-1]:
        source_sigs.update(signatures(p.read_text()))
    assert all(source_sigs[n] == sig for n, sig in cs.items())
    for n in cs:
        assert re.search(r'exact PPMSubset\.(?:(?:Cyclic|Profile)\.)?' + n + r'\b', solution)
    try:
        import yaml
        import jsonschema
    except ImportError as exc:
        raise SystemExit('Metadata audit requires PyYAML and jsonschema: ' + str(exc))
    metadata = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
    schema = json.loads((BASE / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.Draft7Validator.check_schema(schema)
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    assert metadata['status']['sorry_in_definitions'] == 0
    assert metadata['review']['status'] == 'agent-reviewed'
    assert {x['lean'] for x in metadata['alignment']['statements']} == set(config['theorem_names'])
    result = {
        'status': 'passed',
        'kind': 'static-source-and-metadata-only',
        'matched_targets': len(cs),
        'intentional_challenge_placeholders': len(cs),
        'proof_development_holes': 0,
        'added_axiom_declarations': 0,
        'metadata_schema': 'v0.4',
        'lean_compilation': 'not_run',
        'kernel_axiom_audit': 'not_run',
        'comparator': 'not_run',
        'nanoda': 'not_run',
        'scope': 'DAG, general graphs, actual two-profile and zero-graft equivalences; all local modules and matching Solution',
    }
    (BASE / 'checks/static-audit-results.json').write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
