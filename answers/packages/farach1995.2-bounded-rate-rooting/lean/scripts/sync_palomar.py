#!/usr/bin/env python3
"""Regenerate/check standalone Challenge and Solution without invoking Lean."""
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('interval_sum', 'a b c d h hab hcd', 'Lemma 1: interval extension'),
    ('feasible_age_iff', 'R hR t ht h', 'Theorem 2: every feasible root age'),
    ('feasible_iff_clock', 'R hR t ht', 'Theorem 2: simultaneous date feasibility'),
    ('summary_clock_iff', 'R hR t ht', 'Section 2: exact component summaries'),
    ('root_only_insufficient', 'q hq', 'Section 2: descendant obstruction'),
    ('balance_optimal', 'R L a A b B x hR hx0 hxL hx', 'Theorem 3: nearest-leaf balancing'),
    ('balanced_positive', 'L a b hL ha hb', 'Theorem 3: admissible optimal root'),
    ('edge_optimum_iff', 'R L hR hL a b ha hb', 'Corollary 4: exact edge optimum'),
    ('edge_attains', 'L hL a b ha hb', 'Corollary 4: attainment'),
    ('root_interval', 'R L a A b B x hR', 'Theorem 5: every root for R > 1'),
    ('exact_clock_position', 'L a A b B x ha hb', 'Theorem 5: exact-clock endpoint'),
    ('fast_scan_all_correct', 'e', 'Theorem 6: cached traversal correctness'),
    ('all_cuts_count', 'e', 'Theorem 6: actual edge count'),
    ('global_optimum_iff', 'R hR e he', 'Theorem 6: global feasibility threshold'),
    ('global_attains', 'e he', 'Theorem 6: global attainment'),
    ('global_computation', 'e', 'Theorem 6: cached computation of optimum'),
]

def signature(name, text):
    m = re.search(r'\btheorem ' + name + r'\b[\s\S]*? := by', text)
    if not m:
        raise ValueError(f'missing signature: {name}')
    return m.group(0)[:-len(' := by')]

def products():
    defs = (ROOT / 'BoundedRate/Defs.lean').read_text()
    source = '\n'.join(p.read_text() for p in sorted((ROOT/'BoundedRate').glob('*.lean')))
    imports, definitions = defs.split('\n', 1)
    challenge = (imports + '\n' + '/-! Standalone challenge: no solution-library import.\n'
        'The following sixteen theorem holes are intentional and confined to this file. -/\n'
        '-- BEGIN EXACT DEFS COPY\n' + definitions + '-- END EXACT DEFS COPY\n\n'
        'namespace BoundedRateChallenge\n\nopen BoundedRate\n\n')
    solution = ('import BoundedRate.Main\n\n'
        '/-! Source-reviewed, uncompiled solution wrappers. Do not import Challenge here. -/\n'
        'namespace BoundedRateChallenge\n\nopen BoundedRate\n\n')
    for name, args, label in TARGETS:
        sig = signature(name, source)
        prefix = f'/-- {label}. -/\n' + sig
        challenge += prefix + ' := by\n  sorry\n\n'
        solution += prefix + f' := by\n  exact BoundedRate.{name} {args}\n\n'
    challenge += 'end BoundedRateChallenge\n'
    solution += 'end BoundedRateChallenge\n'
    comparator = dict(challenge_module='BoundedRate.Challenge',
        solution_module='BoundedRate.Solution',
        theorem_names=['BoundedRateChallenge.'+x[0] for x in TARGETS],
        definition_names=[], permitted_axioms=['propext','Quot.sound','Classical.choice'],
        enable_nanoda=True)
    return {'Challenge.lean':challenge,'Solution.lean':solution,
            'comparator.json':json.dumps(comparator,indent=2)+'\n'}

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    for name, content in products().items():
        path=ROOT/'palomar/BoundedRate'/name
        if args.check:
            assert path.read_text()==content, f'out of sync: {path}'
        else:
            path.write_text(content)
    if args.check:
        files=list((ROOT/'BoundedRate').glob('*.lean'))+[ROOT/'palomar/BoundedRate/Solution.lean']
        for p in files:
            s=re.sub(r'/\-[\s\S]*?\-/', '', p.read_text())
            s=re.sub(r'--[^\n]*', '', s)
            assert not re.search(r'\b(sorry|admit|axiom|unsafe)\b', s), f'forbidden source token: {p}'
        challenge=(ROOT/'palomar/BoundedRate/Challenge.lean').read_text()
        assert len(re.findall(r'^  sorry$',challenge,re.M))==len(TARGETS)
        assert re.findall(r'^import (.+)$',challenge,re.M)==['Mathlib']
        print(f'PASS: {len(TARGETS)} synchronized targets; exact independent definitions; source proof-hole scan clean. Lean not run.')

if __name__=='__main__':main()
