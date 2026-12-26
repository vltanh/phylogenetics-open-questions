#!/usr/bin/env python3
"""Generate or audit independently stated Palomar targets and shared definitions.

The Challenge imports only Mathlib. All holes there are intentional problem
statements; the Solution imports the proof library. This source audit is not
Lean compilation, kernel checking, or Comparator validation.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Sampling', 'card_states', 'q r'),
    ('Sampling', 'canonical_word_length', 'c'),
    ('Sampling', 'sampling_entry_is_probability', 'z c'),
    ('FullWords', 'frequency_nonnegative', 'z a'),
    ('FullWords', 'frequency_sum', 'z'),
    ('FullWords', 'frequency_injective', 'q r'),
    ('Rank', 'selected_matrix_det', 'hmr hms'),
    ('Rank', 'selected_matrix_det_pos', 'hmr hms'),
    ('Rank', 'sampling_rank', 'q r s'),
    ('FullWords', 'full_word_column', 'q r s w'),
    ('FullWords', 'full_sampling_rank', 'q r s'),
    ('FullWords', 'full_sampling_rank_iff', 'q r s hq'),
    ('Obstruction', 'split_witness_determinant', 'q r w P'),
    ('Obstruction', 'split_witness_rank', 'q r w P hw hP'),
    ('Obstruction', 'no_smaller_factorization', 'q r d w P hw hP A B hAB'),
    ('Obstruction', 'witness_persists', 'q r w P hw hP F hF hF0'),
]


def header(module, name):
    text = (ROOT / 'PomoReduction' / f'{module}.lean').read_text()
    m = re.search(r'(?m)^theorem ' + re.escape(name) + r'\b', text)
    if not m:
        raise AssertionError(name)
    end = text.index(':= by', m.start())
    return text[m.start():end].rstrip()


def outputs():
    defs = (ROOT / 'PomoReduction/Defs.lean').read_text()
    shared = defs[defs.index('-- BEGIN SHARED DEFINITIONS'):
                  defs.index('-- END SHARED DEFINITIONS')+len('-- END SHARED DEFINITIONS')]
    preamble = '\n\nopen PomoReduction\nopen scoped Topology\n\nnamespace PomoReductionChallenge\n\n'
    challenge = 'import Mathlib\n\n' + shared + preamble
    solution = 'import PomoReduction.Obstruction\n' + preamble
    for module, name, args in TARGETS:
        h = header(module, name)
        challenge += h + ' := by\n  sorry\n\n'
        solution += h + ' := by\n  exact PomoReduction.' + name + ' ' + args + '\n\n'
    challenge += 'end PomoReductionChallenge\n'
    solution += 'end PomoReductionChallenge\n'
    config = dict(challenge_module='PomoReduction.Challenge',
                  solution_module='PomoReduction.Solution',
                  theorem_names=['PomoReductionChallenge.'+n for _, n, _ in TARGETS],
                  definition_names=[],
                  permitted_axioms=['propext', 'Quot.sound', 'Classical.choice'],
                  enable_nanoda=True)
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(config, indent=2)+'\n'}


def audit_sources():
    for file in (ROOT/'PomoReduction').glob('*.lean'):
        text = file.read_text()
        # Comments and docstrings are removed before scanning executable tokens.
        text = re.sub(r'/\-.*?\-/', '', text, flags=re.S)
        text = re.sub(r'--[^\n]*', '', text)
        assert not re.search(r'\b(sorry|admit|axiom)\b', text), file
    assert (ROOT/'lean-toolchain').read_text().strip() == 'leanprover/lean4:v4.37.0-rc1'
    manifest = json.loads((ROOT/'lake-manifest.json').read_text())
    mathlib = next(x for x in manifest['packages'] if x['name']=='mathlib')
    assert mathlib['rev']=='31ce06eaadf4a200c0e1407c5f10953cf606b8f8'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for name, content in outputs().items():
        path = ROOT/'palomar/PomoReduction'/name
        if args.check:
            assert path.read_text() == content, f'{name} differs; run sync_targets.py'
        else:
            path.write_text(content)
    audit_sources()
    print(f'{len(TARGETS)} target signatures and shared definitions match; source admissions absent')
    print('This check verifies source synchronization without running Lean or Comparator.')


if __name__ == '__main__':
    main()
