#!/usr/bin/env python3
"""Synchronize independent Palomar definitions and exact target signatures.

This performs source synchronization only. It never invokes Lean or Comparator.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
DEFINITION_MODULES = ['Defs', 'FragmentDefs', 'AlignmentDefs']
TARGETS = [
    ('Balance', 'scalarGap_criterion', 'd a z T hne', 'Theorem 1'),
    ('Balance', 'kernel_gap_criterion', 'K hne', 'Theorem 1'),
    ('Paths', 'profile_weight_factorization', 'K left A', 'Theorem 1'),
    ('Paths', 'profileWeight_reversal', 'K hK A', 'Theorem 1'),
    ('Balance', 'geometricLift_balanced', 'K hK r', 'Theorem 2'),
    ('Fragments', 'finite_boundary_marginal', 'K r edges', 'Theorem 2'),
    ('Fragments', 'fragmentMarginal_eq_wordWeight', 'K r w', 'Theorem 2'),
    ('Fragments', 'tkf2_hidden_fragment_formula', 'p A', 'Theorem 2'),
    ('TKF', 'tkf_balance_identity', 'p', 'Theorem 3'),
    ('TKF', 'fragmentKernel_balanced', 'p', 'Theorem 3'),
    ('TKF', 'tkf2Kernel_balanced', 'p', 'Theorem 3'),
    ('TKF', 'tkf2_profile_reversal', 'p A', 'Theorem 3'),
    ('TKF', 'tkf2_marginal_reversal', 'p A', 'Theorem 3'),
    ('Reversal', 'reverseGap_involutive', 'g', 'Theorem 3'),
    ('Reversal', 'reverseProfile_involutive', 'A', 'Theorem 3'),
    ('Reversal', 'rowLength_reverse', 'side A', 'Theorem 3'),
    ('Reversal', 'homology_reverse', 'A', 'Theorem 3'),
    ('Alignments', 'reverseAlignment_involutive', 'A', 'Theorem 3'),
    ('Alignments', 'reverseAlignment_valid', 'A hA', 'Theorem 3'),
    ('Alignments', 'alignment_rows_reverse', 'A', 'Theorem 3'),
    ('Alignments', 'alignment_homology_reverse', 'A', 'Theorem 3'),
    ('Alignments', 'emissionWeight_reverse', 'π P hrev A', 'Theorem 3'),
    ('Alignments', 'tkf2_joint_reversal', 'p π P hrev A', 'Theorem 3'),
    ('Alignments', 'tkf2_reversal_complete', 'p π P hrev A hA', 'Theorem 3'),
    ('Alignments', 'conditional_reversal', 'p π P hrev prior A hx', 'Corollary 4'),
]


def canonical_definitions():
    pieces = []
    for module in DEFINITION_MODULES:
        text = (ROOT / f'TkfReversal/{module}.lean').read_text()
        pieces.append(text[text.index('namespace TkfReversal'):].rstrip() + '\n')
    return '\n'.join(pieces)


def definition_inventory(definitions):
    stack, declarations = [], []
    for line in definitions.splitlines():
        match = re.match(r'^namespace\s+(\w+)\s*$', line)
        if match:
            stack.append(match[1])
            continue
        if re.match(r'^end(?:\s+\w+)?\s*$', line):
            stack.pop()
            continue
        match = re.match(r'^(?:@\[[^]]+\]\s*)?(def|abbrev|structure|inductive)\s+([\w\']+)', line)
        if match:
            kind, name = match.groups()
            declarations.append({'name': '.'.join(stack + [name]), 'kind': kind})
    if stack:
        raise ValueError('unbalanced canonical definition namespaces')
    return {
        'purpose': 'Concrete canonical declarations copied exactly into Challenge; no definition holes.',
        'namespace': 'TkfReversal',
        'source_modules': DEFINITION_MODULES,
        'source_sha256': hashlib.sha256(definitions.encode()).hexdigest(),
        'declarations': declarations,
        'comparator_policy': 'definition_names is empty: these bodies are concrete dependencies, not permitted definition holes.',
    }


def outputs():
    definitions = canonical_definitions()
    challenge = 'import Mathlib\n\nnoncomputable section\nopen scoped BigOperators Classical\n\n'
    challenge += '/- Independent specification: no proof-library imports. -/\n\n'
    challenge += '-- BEGIN SHARED DEFINITIONS\n' + definitions
    challenge += '-- END SHARED DEFINITIONS\n\nnamespace TkfReversalChallenge\n\nopen TkfReversal\n\n'
    solution = 'import TkfReversal.Main\n\nopen scoped BigOperators Classical\n\nnamespace TkfReversalChallenge\n\nopen TkfReversal\n\n'
    for module, name, args, _ in TARGETS:
        src = (ROOT / f'TkfReversal/{module}.lean').read_text()
        matches = re.findall(rf'(?ms)^theorem {re.escape(name)}\b.*? := by', src)
        if len(matches) != 1:
            raise ValueError(f'expected one signature: {module}.{name}')
        signature = matches[0]
        challenge += signature + '\n  sorry\n\n'
        solution += signature + f'\n  exact TkfReversal.{name} {args}'.rstrip() + '\n\n'
    challenge += 'end TkfReversalChallenge\n'
    solution += 'end TkfReversalChallenge\n'
    config = {
        'challenge_module': 'TkfReversal.Challenge',
        'solution_module': 'TkfReversal.Solution',
        'theorem_names': [f'TkfReversalChallenge.{t[1]}' for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    directory = ROOT / 'palomar/TkfReversal'
    return {
        directory / 'Challenge.lean': challenge,
        directory / 'Solution.lean': solution,
        directory / 'comparator.json': json.dumps(config, indent=2) + '\n',
        directory / 'definitions.json': json.dumps(definition_inventory(definitions), indent=2) + '\n',
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, content in outputs().items():
        if args.check:
            if not path.is_file() or path.read_text() != content:
                raise SystemExit(f'out of sync: {path}')
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(content)
    print(f'{"Checked" if args.check else "Generated"} {len(TARGETS)} targets and independent definitions.')


if __name__ == '__main__':
    main()
