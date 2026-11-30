#!/usr/bin/env python3
"""Static source/statement audit. Does not run Lean, Lake, Comparator, or Nanoda."""
from pathlib import Path
import csv
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parent.parent
LEAN = ROOT / 'lean'


def stripped(text):
    # This source uses ordinary comments with no nested comment blocks.
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def main():
    spec = importlib.util.spec_from_file_location('sync_challenge_defs',
        LEAN / 'scripts/sync_challenge_defs.py')
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    challenge_definitions = []
    for name, expected in module.expected().items():
        path = LEAN / 'palomar/ErasureBasin' / name
        assert path.read_text() == expected, f'{name}: generated statements or definitions differ'
        if path.parent.name == 'ChallengeDefs':
            imports = re.findall(r'^import\s+(.*)$', expected, re.M)
            assert all(i == 'Mathlib' or i.startswith('ErasureBasin.ChallengeDefs.')
                       for i in imports), path
            challenge_definitions.append(path)
    proof_files = sorted((LEAN / 'ErasureBasin').glob('*.lean')) + [
        LEAN / 'palomar/ErasureBasin/Solution.lean']
    for path in proof_files + challenge_definitions:
        source = stripped(path.read_text())
        assert not re.search(r'\b(sorry|admit|sorryAx)\b', source), path
        assert not re.search(r'^\s*(axiom|constant|opaque)\s', source, re.M), path
        assert not re.search(r'\b(unsafe|native_decide)\b', source), path
    challenge = (LEAN / 'palomar/ErasureBasin/Challenge.lean').read_text()
    assert len(re.findall(r'\bsorry\b', stripped(challenge))) == 4
    imports = re.findall(r'^import\s+(.*)$', challenge, re.M)
    assert imports == ['ErasureBasin.ChallengeDefs.Basin'], imports
    comparator = json.loads((LEAN / 'palomar/ErasureBasin/comparator.json').read_text())
    names = ['ErasureBasinChallenge.' + name for _, name, _ in module.TARGETS]
    assert comparator['theorem_names'] == names
    assert comparator['permitted_axioms'] == ['propext', 'Quot.sound', 'Classical.choice']
    mapping = list(csv.DictReader((ROOT / 'docs/theorem-map.tsv').open(), delimiter='\t'))
    for row in mapping:
        text = (LEAN / 'ErasureBasin' / (row['module'] + '.lean')).read_text()
        assert re.search(r'\btheorem ' + re.escape(row['lean_declaration']) + r'\b', text), row
    assert len([r for r in mapping if r['comparator_target'] == 'yes']) == 4
    print(json.dumps({'proof_files': len(proof_files), 'mapped_declarations': len(mapping),
        'challenge_definition_modules': len(challenge_definitions),
        'comparator_targets': len(names), 'library_and_solution_holes': 0,
        'challenge_holes': 4, 'custom_axiom_declarations': 0,
        'shared_constructions_and_statements': 'exact source match',
        'lean_compilation': 'outside this check', 'kernel_verification': 'outside this check',
        'status': 'static source audit passed'}, indent=2))


if __name__ == '__main__':
    main()
