#!/usr/bin/env python3
"""Check shared definition-only imports and regenerate independent Palomar statements.

Definitions are imported, never textually copied: this preserves Lean constant
identity across the separately exported Challenge and Solution environments.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
NS = 'ExchangeableClades'
OUT = ROOT / 'palomar' / NS
CONTEXT = {
    'pair': 'variable {α β : Type*} [DecidableEq α] [DecidableEq β]\n',
    'cut': 'variable {α β Ω Ξ : Type*} [DecidableEq α] [DecidableEq β]\n'
           '    [Fintype β] [Fintype Ω] [Fintype Ξ] {r : ℕ}\n',
    'none': '',
}
TARGETS = [
    ('Exchangeability', 'weightedScore_equivariant', 'pair', 'e s a b'),
    ('Model', 'continuation_is_actual_clade_count', 'pair', 'hh hd hne past hpast hij ha hb'),
    ('Model', 'clade_marginals_determine_scores', 'pair', 'p H a b'),
    ('Main', 'cut_gap', 'cut', 'p H q s tag hp hH hresolved hab hac hbc ha hb hc'),
    ('Main', 'legal_cut_recovers_triple', 'cut',
     'p resolvedSchedule resolvedHistory q s tag hp hpositive hlegal hresolved hab hac hbc ha hb hc'),
    ('LambdaRates', 'lambdaFunctional_tagged_pair_rate', 'none', 'F ha hb hab L'),
]


def without_comments(text):
    return re.sub(r'--[^\n]*', '', re.sub(r'/\-.*?\-/', '', text, flags=re.S))


def imports(text):
    return re.findall(r'^(?:public\s+)?import\s+(\S+)', text, flags=re.M)


def make(solution):
    imp = f'public import {NS}.Main\n' if solution else (
        f'public import {NS}.ModelDefs\npublic import {NS}.LambdaDefs\n')
    result = ('module\n\n' + imp + '\n@[expose] public section\n\n'
              'noncomputable section\nopen scoped BigOperators\n'
              f'open {NS}\n\nnamespace {NS}Challenge\n')
    for module, name, ctx, args in TARGETS:
        text = (ROOT / NS / f'{module}.lean').read_text()
        match = re.search(rf'^theorem {name}\b(.*?)\s*:=\s*by\b', text, flags=re.M | re.S)
        if match is None:
            raise AssertionError(f'Missing theorem {name}')
        result += '\nsection\n' + CONTEXT[ctx] + f'\ntheorem {name}' + match.group(1)
        proof = f'exact {NS}.{name} {args}' if solution else 'sorry'
        result += f' := by\n  {proof}\n\nend\n'
    return result + f'\nend {NS}Challenge\n'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    allowed = {f'{NS}.{name}' for name in ('Defs', 'ModelDefs', 'LambdaDefs')}
    for name in allowed:
        text = without_comments((ROOT / (name.replace('.', '/') + '.lean')).read_text())
        assert all(i.startswith('Mathlib.') or i in allowed for i in imports(text))
        assert not re.search(r'\b(theorem|lemma|axiom|opaque|sorry|admit|unsafe)\b', text), name
    OUT.mkdir(parents=True, exist_ok=True)
    for solution in (False, True):
        path = OUT / ('Solution.lean' if solution else 'Challenge.lean')
        expected = make(solution)
        if args.check:
            assert path.read_text() == expected, f'Stale {path}'
        else:
            path.write_text(expected)
    config = {
        'challenge_module': f'{NS}.Challenge',
        'solution_module': f'{NS}.Solution',
        'theorem_names': [f'{NS}Challenge.{name}' for _, name, _, _ in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    config_path = OUT / 'comparator.json'
    if args.check:
        assert json.loads(config_path.read_text()) == config
    else:
        config_path.write_text(json.dumps(config, indent=2) + '\n')
    for path in (ROOT / NS).glob('*.lean'):
        assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', without_comments(path.read_text())), path
    print('PASS: theorem-free shared definitions; independent Challenge; identical explicit statements')


if __name__ == '__main__':
    main()
