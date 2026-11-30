#!/usr/bin/env python3
"""Synchronize standalone specifications and audit source-level agreement.

This script does not parse/elaborate Lean and never calls a Lean compiler.
"""
from pathlib import Path
import argparse
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parents[1]
CANON = ROOT / 'QuartetEvidence'
PALOMAR = ROOT / 'palomar/QuartetEvidence'
TARGETS = {
    'raw_eq_fourier': 'a b c d t x',
    'raw13_eq_fourier': 'a b c d t x',
    'raw14_eq_fourier': 'a b c d t x',
    'contrast_ternary': 'x y',
    'observed_plus': 'q',
    'observed_minus': 'q',
    'observed_zero': 'q',
    'observed_correct_split': 'a b c d t',
    'observed_wrong_split': 'a b c d t',
    'observed_third_split': 'a b c d t',
    'signal_formula': 'a b c d t',
    'activity_formula': 'a b c d t',
    'null_law_in_triangle': 'hs ht hu',
    'null_vertices': '',
    'null_convex_coefficients': 'p hp',
    'admissible_iff_universal': 'e',
    'actual_family_iff': 'e',
    'closed_frontier': 'e he',
    'frontier_undominated': 'e f he hf hp hm hz',
    'finite_hitting_bound': 'p hp W hW hstep B hB n h',
    'anytime_bound': 'p hp f hf B hB',
    'cfn_anytime_bound': 'ha hb hc hd ht f hf B hB',
    'low_oracle_admissible': 'p hp hr',
    'high_oracle_admissible': 'p hp hr',
    'low_oracle_optimal': 'p e hp hpp hr he hep',
    'high_oracle_optimal': 'p e hp hpp hr he hep',
    'null_growth_nonpositive': 'p e hp he hep',
    'scaled_alternative': 'p m r hp hm horder hr hface',
    'boundary_gain': '',
    'boundary_sign_bound': 'w hw',
}


def signatures(text):
    return {m.group(1): m.group(0) for m in re.finditer(
        r'^theorem\s+([A-Za-z0-9_]+)\b[\s\S]*?\s*:=\s*by', text, re.M)}


def generated():
    sources = '\n'.join(f.read_text() for f in sorted(CANON.glob('*.lean')))
    sig = signatures(sources)
    defs = (CANON / 'Defs.lean').read_text()
    shared = defs[defs.index('noncomputable section'):].strip()
    challenge = ('import Mathlib\n\nset_option autoImplicit false\n\n'
                 '-- BEGIN SHARED DEFINITIONS\n' + shared +
                 '\n-- END SHARED DEFINITIONS\n\nnamespace QuartetEvidenceChallenge\n'
                 'open QuartetEvidence\n\n')
    solution = ('import QuartetEvidence.Optimality\n\nset_option autoImplicit false\n\n'
                'namespace QuartetEvidenceChallenge\nopen QuartetEvidence\n\n')
    for name, args in TARGETS.items():
        challenge += sig[name] + '\n  sorry\n\n'
        solution += sig[name] + '\n  exact QuartetEvidence.' + name + (' ' + args if args else '') + '\n\n'
    challenge += 'end QuartetEvidenceChallenge\n'
    solution += 'end QuartetEvidenceChallenge\n'
    comparator = {
        'challenge_module': 'QuartetEvidence.Challenge',
        'solution_module': 'QuartetEvidence.Solution',
        'theorem_names': ['QuartetEvidenceChallenge.'+x for x in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext','Quot.sound','Classical.choice'],
        'enable_nanoda': True,
    }
    audit = 'import QuartetEvidence.Optimality\n\n' + ''.join(
        '#print axioms QuartetEvidence.'+name+'\n' for name in TARGETS)
    return {'Challenge.lean': challenge, 'Solution.lean': solution,
            'comparator.json': json.dumps(comparator,indent=2)+'\n'}, audit, shared


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    artifacts,audit,shared=generated()
    if args.write:
        PALOMAR.mkdir(parents=True,exist_ok=True)
        for name,content in artifacts.items():
            (PALOMAR/name).write_text(content)
        (ROOT/'scripts/Audit.lean').write_text(audit)
    for name,content in artifacts.items():
        if (PALOMAR/name).read_text()!=content:
            raise AssertionError(f'{name} is stale; run with --write')
    proofs=list(CANON.glob('*.lean'))+[PALOMAR/'Solution.lean']
    forbidden=re.compile(r'\b(sorry|admit|axiom|native_decide|unsafe)\b')
    for file in proofs:
        text=file.read_text()
        # The production sources contain no nested block comments.
        text=re.sub(r'/\-[\s\S]*?\-/','',text)
        text=re.sub(r'--[^\n]*','',text)
        if forbidden.search(text):
            raise AssertionError(f'Forbidden proof token in {file}')
    challenge=(PALOMAR/'Challenge.lean').read_text()
    if re.search(r'import\s+QuartetEvidence',challenge):
        raise AssertionError('Challenge imports project definitions or proofs')
    assert len(re.findall(r'\bsorry\b',challenge))==len(TARGETS)
    cs=signatures(challenge)
    ss=signatures((PALOMAR/'Solution.lean').read_text())
    assert cs==ss and set(cs)==set(TARGETS)
    report={'status':'passed','theorem_targets':len(TARGETS),
            'challenge_holes':len(TARGETS),'proof_holes':0,
            'definition_sha256':hashlib.sha256(shared.encode()).hexdigest(),
            'lean_compilation':'not run','comparator_execution':'not run'}
    print(json.dumps(report,indent=2))


if __name__=='__main__':
    main()
