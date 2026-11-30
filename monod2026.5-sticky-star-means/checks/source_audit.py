#!/usr/bin/env python3
"""Static statement/definition/structure-conversion checks, without Lean elaboration."""
from pathlib import Path
import importlib.util
import json
import re

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT/'lean'
PALOMAR = LEAN/'palomar/StickyStar'


def strip_comments(text):
    out = []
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
                out.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            out.append(text[i])
            i += 1
    assert depth == 0, 'Unclosed Lean block comment'
    return ''.join(out)


def signature(text, name):
    start = text.index('theorem '+name+' ')
    end = text.index(' :=', start)
    return text[start:end]


def main():
    spec = importlib.util.spec_from_file_location('sync_sticky_star', LEAN/'scripts/sync_submission.py')
    generator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(generator)
    challenge = (PALOMAR/'Challenge.lean').read_text()
    solution = (PALOMAR/'Solution.lean').read_text()
    config = json.loads((PALOMAR/'comparator.json').read_text())
    expected_names = [generator.NAMESPACE+'.'+name for _, name, _, _ in generator.TARGETS]
    assert config['theorem_names'] == expected_names
    expected_prefix = generator.independent_prefix().strip()
    first = generator.TARGETS[0][1]
    prefix = lambda text: text.split('theorem '+first+' ')[0].strip()
    assert prefix(challenge) == expected_prefix
    assert prefix(solution.replace('import StickyStar.Construction', 'import Mathlib')) == expected_prefix
    assert 'import StickyStar' not in challenge
    assert 'StickyStar.' not in strip_comments(challenge)
    for module, name, _, mode in generator.TARGETS:
        expected = generator.target_signature(module, name)
        assert signature(challenge, name) == expected, name
        assert signature(solution, name) == expected, name
        start = solution.index('theorem '+name+' ')
        end = solution.find('\ntheorem ', start+1)
        proof = solution[start:end if end >= 0 else None]
        if mode == 'extremes_in':
            assert "have hU' : StickyStar.Extremes U low high" in proof, name
            assert '⟨hU.lower, hU.upper, hU.cherry, hU.root⟩' in proof, name
        elif mode == 'extremes_out':
            assert 'have hU := StickyStar.comb_extremes n' in proof, name
            assert 'exact ⟨hU.lower, hU.upper, hU.cherry, hU.root⟩' in proof, name
    for path in list((LEAN/'StickyStar').glob('*.lean')) + [PALOMAR/'Solution.lean']:
        code = strip_comments(path.read_text())
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b', code), path
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge))) == len(generator.TARGETS)
    print(json.dumps({
        'targets': len(generator.TARGETS),
        'literal_statement_alignment': True,
        'independent_definitions_match_library': True,
        'extremes_hypothesis_conversions': 6,
        'extremes_conclusion_conversions': 1,
        'library_solution_holes': 0,
        'lean_compiled': False,
        'comparator_run': False,
    }, indent=2))


if __name__ == '__main__':
    main()
