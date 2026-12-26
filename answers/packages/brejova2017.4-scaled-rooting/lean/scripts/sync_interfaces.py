"""Generate or source-check independent Palomar interfaces; never execute Lean."""

import argparse
import json
from pathlib import Path
import re

LEAN = Path(__file__).resolve().parents[1]
PROJECT = 'ScaledReconciliation'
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
    """Read explicit top-level named binders; implicit instances are inferred."""
    rest, args = header.split(name, 1)[1].lstrip(), []
    while rest and rest[0] in '([{':
        opener, depth, end = rest[0], 0, None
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
    definitions = ['PrefixDefs']
    if (LEAN/PROJECT/'CellDefs.lean').exists():
        definitions.append('CellDefs')
    shared = []
    for module in definitions:
        text = (LEAN/PROJECT/f'{module}.lean').read_text()
        if text.count(BEGIN) != 1 or text.count(END) != 1:
            raise ValueError(f'{module} needs exactly one pair of shared markers')
        shared.append(text.split(BEGIN, 1)[1].split(END, 1)[0])
    sources = {name: (LEAN/PROJECT/f'{name}.lean').read_text()
               for name in {target['module'] for target in targets}}
    opening = ('open scoped BigOperators\nopen ScaledReconciliation\n'
               'noncomputable section\nnamespace ScaledReconciliationChallenge\n\n'
               'universe u v\nvariable {ι : Type u} {κ : Type v}\n'
               'variable (G : PrefixTree ι) (S : PrefixTree κ) (μ : ι → κ)\n\n')
    challenge = 'import Mathlib\n\n' + BEGIN + '\n'.join(shared) + END + '\n\n' + opening
    imports = '\n'.join(f'import {PROJECT}.{module}' for module in sorted(sources))
    solution = imports + '\n\n' + opening
    for target in targets:
        name = target['name']
        header = statement(sources[target['module']], name)
        args = ' '.join(x for x in (target.get('context', ''), explicit_arguments(header, name)) if x)
        challenge += header + ' := by\n  sorry\n\n'
        solution += header + f' := by\n  exact {PROJECT}.{name} {args}\n\n'
    challenge += 'end ScaledReconciliationChallenge\nend\n'
    solution += 'end ScaledReconciliationChallenge\nend\n'
    comparator = {'challenge_module': f'{PROJECT}.Challenge',
                  'solution_module': f'{PROJECT}.Solution',
                  'theorem_names': [f'ScaledReconciliationChallenge.{t["name"]}' for t in targets],
                  'definition_names': [],
                  'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
                  'enable_nanoda': True}
    audit = imports + '\n\n' + ''.join(f'#print axioms {PROJECT}.{t["name"]}\n' for t in targets)
    return {LEAN/f'palomar/{PROJECT}/Challenge.lean': challenge,
            LEAN/f'palomar/{PROJECT}/Solution.lean': solution,
            LEAN/f'palomar/{PROJECT}/comparator.json': json.dumps(comparator, indent=2)+'\n',
            LEAN/'scripts/Audit.lean': audit}


def main(check):
    for path, text in outputs().items():
        if check:
            assert path.read_text() == text, f'Out-of-date interface: {path}'
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
    pattern = r'\b(sorry|admit|axiom|native_decide)\b'
    for path in (LEAN/PROJECT).glob('*.lean'):
        assert not re.search(pattern, strip_comments(path.read_text())), path
    solution = LEAN/f'palomar/{PROJECT}/Solution.lean'
    assert not re.search(pattern, strip_comments(solution.read_text())), solution
    count = len(json.loads((LEAN/'scripts/targets.json').read_text()))
    print(f'{count} exact theorem interfaces; canonical definitions synchronized; no source admissions.')
    print('Source check only. Lean, Comparator, NanoDa and the axiom audit were not run.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    main(parser.parse_args().check)
