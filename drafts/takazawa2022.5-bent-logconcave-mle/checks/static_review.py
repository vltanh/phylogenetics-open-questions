#!/usr/bin/env python3
"""Static artifact verification. Deliberately does not execute Lean."""
from pathlib import Path
import importlib.util
import json
import re
import sys
import yaml
import jsonschema

ROOT = Path(__file__).resolve().parents[1]


def lean_without_comments(s):
    # Lean comments nest; remove them without confusing ordinary proof tokens.
    out = []
    i = depth = 0
    while i < len(s):
        if s[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and s[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth:
            i += 1
        elif s[i:i+2] == '--':
            end = s.find('\n', i)
            i = len(s) if end < 0 else end
        else:
            out.append(s[i])
            i += 1
    assert depth == 0, 'unclosed Lean comment'
    return ''.join(out)


def main():
    spec = importlib.util.spec_from_file_location('sync', ROOT/'lean/scripts/sync_challenge_defs.py')
    sync = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(sync)
    for path, expected in sync.products().items():
        assert path.read_text() == expected, str(path) + ' differs from canonical sources'
    canonical = sorted((ROOT/'lean/BentLikelihood').glob('*.lean'))
    solution = ROOT/'lean/palomar/BentLikelihood/Solution.lean'
    forbidden = r'\b(sorry|admit|axiom|unsafe)\b'
    for p in canonical + [solution]:
        assert not re.search(forbidden, lean_without_comments(p.read_text())), str(p)
    challenge = ROOT/'lean/palomar/BentLikelihood/Challenge.lean'
    clean = lean_without_comments(challenge.read_text())
    assert len(re.findall(r'\bsorry\b', clean)) == len(sync.TARGETS)
    assert re.findall(r'^import (.*)$', clean, flags=re.M) == ['Mathlib']
    assert re.findall(r'^theorem (\w+)\b', clean, flags=re.M) == sync.TARGETS
    config = json.loads((challenge.parent/'comparator.json').read_text())
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert config['enable_nanoda'] is True
    metadata = yaml.safe_load((challenge.parent/'formalization.yaml').read_text())
    schema = json.loads((ROOT/'research/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    numerical = json.loads((ROOT/'checks/verification-results.json').read_text())
    assert numerical['status'] == 'pass'
    assert (ROOT/'docs/paper.pdf').read_bytes().startswith(b'%PDF-')
    source = json.loads((ROOT/'research/source-question.json').read_text())
    assert source[0]['id'] == 'takazawa2022.5'
    report = {'status': 'pass', 'lean_executed': False, 'canonical_modules': len(canonical),
              'canonical_theorems': sum(len(re.findall(r'^theorem ', p.read_text(), re.M)) for p in canonical),
              'challenge_targets': len(sync.TARGETS), 'challenge_holes': len(sync.TARGETS),
              'canonical_and_solution_source_holes': 0, 'custom_axiom_declarations': 0,
              'definition_and_signature_sync': 'exact', 'standalone_solution_sync': 'exact',
              'metadata_schema': 'official v0.4: pass',
              'independent_check_count': numerical['total_checks'],
              'note': 'Static source checks do not establish Lean elaboration or kernel acceptance.'}
    (ROOT/'checks/static-review.json').write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps(report, indent=2))

if __name__ == '__main__':
    main()
