#!/usr/bin/env python3
"""Static consistency checks only. Does not compile or kernel-check Lean."""
from pathlib import Path
import json
import re

ROOT = Path(__file__).resolve().parent.parent


def statements(text):
    text = strip_comments(text)
    return {m.group(1): re.sub(r'\s+', ' ', m.group(0)).strip()
            for m in re.finditer(r'\btheorem\s+(\w+)\b[\s\S]*?(?=\s*:=\s*by)', text)}


def strip_comments(text):
    # Sufficient for these files: their block comments have no nesting.
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-[\s\S]*?\-/', '', text))


def main():
    package = ROOT / 'palomar/TripletMax'
    challenge_text = (package / 'Challenge.lean').read_text()
    solution_text = (package / 'Solution.lean').read_text()
    challenge, solution = statements(challenge_text), statements(solution_text)
    config = json.loads((package / 'comparator.json').read_text())
    names = {name.split('.')[-1] for name in config['theorem_names']}
    assert set(challenge) == set(solution) == names
    library = {}
    for path in (ROOT / 'TripletMax').glob('*.lean'):
        library.update(statements(path.read_text()))
    for name in names:
        assert challenge[name] == solution[name] == library[name], name
    for path in list((ROOT / 'TripletMax').glob('*.lean')) + [package / 'Solution.lean']:
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', strip_comments(path.read_text())), path
    assert not re.search(r'^import\s+TripletMax', challenge_text, re.M)
    assert len(re.findall(r'\bsorry\b', strip_comments(challenge_text))) == len(names)
    print(f'PASS: {len(names)} exact source/Challenge/Solution signatures; '
          'no admitted proved-source declarations or local Challenge imports.')
    print('Static checks only; Lean compilation, axiom audits, and Comparator have not run.')


if __name__ == '__main__':
    main()
