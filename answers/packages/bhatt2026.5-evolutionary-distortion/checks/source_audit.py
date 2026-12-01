#!/usr/bin/env python3
"""Self-contained source/metadata audit; never invokes Lean or Comparator."""
from pathlib import Path
import importlib.util
import json
import re
import subprocess
import sys

import jsonschema
import yaml

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / 'lean'
PALOMAR = LEAN / 'palomar/EvolutionaryDistortion'


def strip_comments(text):
    """Remove Lean line comments and nested block comments, preserving lines."""
    result = []
    index = depth = 0
    while index < len(text):
        if text.startswith('/-', index):
            depth += 1
            index += 2
        elif depth and text.startswith('-/', index):
            depth -= 1
            index += 2
        elif depth:
            if text[index] == '\n':
                result.append('\n')
            index += 1
        elif text.startswith('--', index):
            end = text.find('\n', index)
            index = len(text) if end < 0 else end
        else:
            result.append(text[index])
            index += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(result)


def signature(text, name):
    match = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*? := by\n', text, re.M)
    assert match, f'Missing theorem {name}'
    return match.group(0).removesuffix(' := by\n')


def main():
    subprocess.run([sys.executable, str(LEAN / 'scripts/sync_challenge.py'), '--check'], check=True)
    spec = importlib.util.spec_from_file_location('sync_evolutionary_distortion', LEAN / 'scripts/sync_challenge.py')
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    assert len(generator.TARGETS) == 26
    challenge = (PALOMAR / 'Challenge.lean').read_text()
    solution = (PALOMAR / 'Solution.lean').read_text()
    config = json.loads((PALOMAR / 'comparator.json').read_text())
    expected_names = ['EvolutionaryDistortionChallenge.' + name for _, name, _ in generator.TARGETS]
    assert config['theorem_names'] == expected_names
    assert config['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    assert config['enable_nanoda'] is True
    imports = re.findall(r'^import\s+(.+)$', strip_comments(challenge), re.M)
    assert imports == ['Mathlib'], 'Challenge must not import the solution library'
    copied_definitions = challenge.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('\n-- END SHARED DEFINITIONS', 1)[0]
    library_definitions = (LEAN / 'EvolutionaryDistortion/Defs.lean').read_text().removeprefix('import Mathlib\n').strip()
    assert copied_definitions == library_definitions, 'Independent shared definitions differ'
    for module, name, _ in generator.TARGETS:
        expected = signature((LEAN / f'EvolutionaryDistortion/{module}.lean').read_text(), name)
        assert signature(challenge, name) == expected, name
        assert signature(solution, name) == expected, name
    sources = sorted((LEAN / 'EvolutionaryDistortion').glob('*.lean'))
    sources += [LEAN / 'EvolutionaryDistortion.lean', PALOMAR / 'Solution.lean']
    for path in sources:
        code = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), str(path)
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == 26
    metadata = yaml.safe_load((PALOMAR / 'formalization.yaml').read_text())
    schema = json.loads((ROOT / 'checks/formalization-v0.4.schema.json').read_text())
    jsonschema.validate(metadata, schema)
    assert metadata['status']['sorry_count'] == 0
    assert metadata['status']['sorry_in_definitions'] == 0
    assert metadata['status']['axioms'] == []
    assert {item['lean'] for item in metadata['alignment']['statements']} == set(expected_names)
    assert metadata['review']['status'] == 'self-assessed'
    assert 'uncompiled' in metadata['project']['description'].lower()
    assert 'uncompiled' in (ROOT / 'README.md').read_text().lower()
    print(json.dumps({
        'targets': 26,
        'literal_statement_alignment': True,
        'independent_definitions_match_library': True,
        'challenge_imports': imports,
        'reviewed_source_files': len(sources),
        'library_solution_holes': 0,
        'intended_challenge_holes': 26,
        'metadata_schema': 'v0.4 PASS',
        'lean_compiled': False,
        'kernel_verified': False,
        'comparator_run': False,
        'status': 'STATIC CHECKS PASS',
    }, indent=2))


if __name__ == '__main__':
    main()
