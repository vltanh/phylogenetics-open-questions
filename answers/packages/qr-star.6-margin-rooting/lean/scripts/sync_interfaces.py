"""Generate or source-check independent Palomar theorem interfaces; never run Lean."""

import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
BEGIN, END = '-- BEGIN SHARED DEFINITIONS', '-- END SHARED DEFINITIONS'


def strip_comments(text):
    text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


def statement(text, name):
    match = re.search(r'^theorem\s+' + re.escape(name) + r'\b', text, flags=re.M)
    if not match:
        raise ValueError(f'Missing theorem {name}')
    start, depth = match.start(), 0
    for i in range(match.end(), len(text)-1):
        if text[i] in '([{':
            depth += 1
        elif text[i] in ')]}':
            depth -= 1
        elif text[i:i+2] == ':=' and depth == 0:
            return text[start:i].rstrip()
    raise ValueError(f'Missing theorem proof for {name}')


def explicit_arguments(header, name):
    """Read named top-level explicit binders, leaving implicit instances inferred."""
    rest = header.split(name, 1)[1].lstrip()
    args = []
    while rest and rest[0] in '([{':
        opener = rest[0]
        depth, end = 0, None
        for i, char in enumerate(rest):
            if char in '([{':
                depth += 1
            elif char in ')]}':
                depth -= 1
                if depth == 0:
                    end = i
                    break
        if end is None:
            raise ValueError(f'Unclosed binder in {name}')
        if opener == '(':
            names = rest[1:end].split(':', 1)[0].split()
            if not names or any(not re.fullmatch(r'[^\s:(){}\[\]]+', x) for x in names):
                raise ValueError(f'Unsupported explicit binder in {name}')
            args.extend(names)
        rest = rest[end+1:].lstrip()
    if not rest.startswith(':'):
        raise ValueError(f'Unrecognized theorem header for {name}')
    return ' '.join(args)


def outputs():
    targets = json.loads((LEAN/'scripts/targets.json').read_text())
    shared = '\n'.join((LEAN/f'MarginRooting/{module}.lean').read_text()
                       .split(BEGIN, 1)[1].split(END, 1)[0]
                       for module in ('TableData', 'Defs'))
    sources = '\n'.join(path.read_text() for path in sorted((LEAN/'MarginRooting').glob('*.lean')))
    opening = 'open scoped BigOperators Topology\nopen MeasureTheory ProbabilityTheory Filter\n'
    prefix = opening + '\nopen MarginRooting\nnamespace MarginRootingChallenge\n\n' \
             'variable {Γ E Q : Type*} [MeasurableSpace Γ] [Fintype Q] [Nonempty Q]\n\n'
    challenge = 'import Mathlib\n\n' + opening + '\nnamespace MarginRooting\n' \
                + BEGIN + shared + END + '\nend MarginRooting\n\n' + prefix
    solution = 'import MarginRooting.Schedule\n\n' + prefix
    for target in targets:
        name = target['name']
        header = statement(sources, name)
        args = explicit_arguments(header, name)
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + f' := by\n  exact MarginRooting.{name} {args}\n\n'
    challenge += 'end MarginRootingChallenge\n'
    solution += 'end MarginRootingChallenge\n'
    comparator = {'challenge_module': 'MarginRooting.Challenge',
                  'solution_module': 'MarginRooting.Solution',
                  'theorem_names': [f'MarginRootingChallenge.{t["name"]}' for t in targets],
                  'definition_names': [],
                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
                  'enable_nanoda': True}
    audit = 'import MarginRooting.Schedule\n\n' + ''.join(
        f'#print axioms MarginRooting.{t["name"]}\n' for t in targets)
    return {LEAN/'palomar/MarginRooting/Challenge.lean': challenge,
            LEAN/'palomar/MarginRooting/Solution.lean': solution,
            LEAN/'palomar/MarginRooting/comparator.json': json.dumps(comparator, indent=2)+'\n',
            LEAN/'scripts/Audit.lean': audit}


def main(check):
    generated = outputs()
    for path, text in generated.items():
        if check:
            assert path.read_text() == text, f'Out-of-date interface: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    pattern = r'\b(sorry|admit|axiom|native_decide)\b'
    for path in (LEAN/'MarginRooting').glob('*.lean'):
        assert not re.search(pattern, strip_comments(path.read_text())), path
    solution = LEAN/'palomar/MarginRooting/Solution.lean'
    assert not re.search(pattern, strip_comments(solution.read_text())), solution
    count = len(json.loads((LEAN/'scripts/targets.json').read_text()))
    print(f'{count} exact theorem interfaces; canonical shared definitions match; no source admissions.')
    print('Source check only. Lean, Comparator, NanoDa and the axiom audit were not run.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
