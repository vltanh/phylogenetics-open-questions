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
DEFINITION_MODULES = ['Defs', 'PartitionDefs', 'AlignmentDefs', 'OptimizationDefs']
TARGETS = [
    ('Partition', 'iid_assignment_weights_sum', 'π hsum', 'Lemma 2.1'),
    ('Partition', 'partitionMass_factorization', 'π component c', 'Lemma 2.1'),
    ('Partition', 'partitionMass_compatible_formula', 'π hsum component c state hc', 'Lemma 2.1'),
    ('Partition', 'partitionMass_eq_zero_of_incompatible', 'π component c h', 'Lemma 2.1'),
    ('Partition', 'partitionMass_le_columnBound', 'π hπ hsum component c', 'Lemma 2.1'),
    ('Partition', 'forestMixture_le_columnBound', 'π hπ hsum weight hw hweight component c', 'Lemma 2.1'),
    ('Partition', 'partitionMass_eq_columnBound_iff', 'π hπ0 hπ1 hsum component c', 'Lemma 2.1'),
    ('Partition', 'zeroMass_eq_partitionMass', 'π c', 'Lemma 2.1 / equation (4)'),
    ('Alignment', 'row_sublist_expand', 'A i', 'Theorem 3.1'),
    ('Alignment', 'expand_realizes_common', 'A input hA', 'Theorem 3.1'),
    ('Alignment', 'wordWeight_expand', 'π A', 'Theorem 3.1'),
    ('Alignment', 'greedyAlignment_realizes', 'input w', 'Theorem 3.1'),
    ('Alignment', 'greedyAlignment_weight', 'π hπ input w', 'Theorem 3.1'),
    ('Alignment', 'exists_nonempty_alignment_of_common', 'π hπ hπsum input w hw', 'Theorem 3.1'),
    ('Alignment', 'row_removeGapColumns', 'A i', 'Theorem 3.1: nonempty-column convention'),
    ('Alignment', 'zeroLikelihood_removeGapColumns', 'π hπ A', 'Theorem 3.1: nonempty-column convention'),
    ('Alignment', 'removeGapColumns_nonempty', 'A', 'Theorem 3.1: nonempty-column convention'),
    ('Existence', 'expand_length_le', 'A', 'Theorem 3.1: finite maximum'),
    ('Existence', 'bounded_common_dominator', 'π hπ hsum input w hw', 'Theorem 3.1: finite maximum'),
    ('Existence', 'exists_best_common', 'π hπ hsum input', 'Theorem 3.1: finite maximum'),
    ('Existence', 'exists_optimal_zero_alignment', 'π hπ hsum input', 'Theorem 3.1'),
    ('Optimization', 'zeroLikelihood_le_expand', 'π hπ hsum A', 'Theorem 3.1'),
    ('Optimization', 'forestLikelihood_le_expand', 'π hπ hsum weight hw hweight component A', 'Theorem 3.1'),
    ('Optimization', 'dominating_zero_alignment', 'π hπ hsum weight hw hweight component A input hA', 'Theorem 3.1'),
    ('Optimization', 'zero_feasibility_iff', 'π hπ hsum input threshold', 'Theorem 3.1'),
    ('Optimization', 'optimal_common_witness', 'π hπ hsum input w hbest', 'Theorem 3.1'),
    ('Optimization', 'optimal_common_upper', 'π hπ hsum weight hw hweight component A input hA w hbest', 'Theorem 3.1 / Corollary 3.2'),
    ('Optimization', 'uniform_wordWeight', 'ρ w', 'Corollary 3.2'),
    ('Optimization', 'uniform_threshold', 'hρ hρ1 w k', 'Corollary 3.2'),
    ('Optimization', 'uniform_feasibility_iff', 'hρ hρ1 hsum input k', 'Corollary 3.2'),
    ('Optimization', 'estimated_composition_feasibility', 'Allowed hprob input threshold', 'Corollary 3.3'),
    ('Saturation', 'list_product_eq_iff', 'items score bound hscore hle hbound', 'Proposition 4.1'),
    ('Saturation', 'list_attainment_iff', 'items score bound target hscore hle hbound htarget', 'Proposition 4.1'),
    ('Optimality', 'forestLikelihoodFrom_indexed', 'π weight component start A', 'Proposition 4.1'),
    ('Optimality', 'indexed_bound_product', 'π start A', 'Proposition 4.1'),
    ('Optimality', 'forest_optimal_iff', 'π hπ hsum weight hw hweight component A input hA w hbest', 'Proposition 4.1'),
    ('Partition', 'forestMixture_eq_columnBound_iff', 'π hπ0 hπ1 hsum weight hw hweight component c', 'Proposition 4.1'),
    ('Optimality', 'forest_optimal_certificate', 'π hπ0 hπ1 hsum weight hw hweight component A input hA w hbest', 'Proposition 4.1'),
    ('Partition', 'shared_saturation_iff', 'π hπ hsum component A', 'Proposition 4.1: shared-parameter criterion'),
    ('Optimization', 'k80_counterexample', '', 'Section 5: exact scalar certificate'),
]


def canonical_definitions():
    pieces = []
    for module in DEFINITION_MODULES:
        text = (ROOT / f'TrivialAlignment/{module}.lean').read_text()
        pieces.append(text[text.index('namespace TrivialAlignment'):].rstrip() + '\n')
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
        match = re.match(r'^(?:@\[[^]]+\]\s*)?(def|abbrev|structure)\s+([\w\']+)', line)
        if match:
            kind, name = match.groups()
            declarations.append({'name': '.'.join(stack + [name]), 'kind': kind})
    if stack:
        raise ValueError('unbalanced canonical definition namespaces')
    return {
        'purpose': 'Concrete canonical declarations copied exactly into Challenge; no definition holes.',
        'namespace': 'TrivialAlignment',
        'source_modules': DEFINITION_MODULES,
        'source_sha256': hashlib.sha256(definitions.encode()).hexdigest(),
        'declarations': declarations,
        'comparator_policy': 'definition_names is empty: these bodies are concrete dependencies, not permitted definition holes.',
    }


def outputs():
    definitions = canonical_definitions()
    challenge = 'import Mathlib\n\nnoncomputable section\nopen scoped BigOperators List Classical\n\n'
    challenge += '/- Independent specification: no proof-library imports. -/\n\n'
    challenge += '-- BEGIN SHARED DEFINITIONS\n' + definitions
    challenge += '-- END SHARED DEFINITIONS\n\nnamespace TrivialAlignmentChallenge\n\nopen TrivialAlignment\n\n'
    solution = 'import TrivialAlignment.Main\n\nopen scoped BigOperators List Classical\n\nnamespace TrivialAlignmentChallenge\n\nopen TrivialAlignment\n\n'
    for module, name, args, _ in TARGETS:
        src = (ROOT / f'TrivialAlignment/{module}.lean').read_text()
        matches = re.findall(rf'(?ms)^theorem {re.escape(name)}\b.*? := by', src)
        if len(matches) != 1:
            raise ValueError(f'expected one signature: {module}.{name}')
        signature = matches[0]
        challenge += signature + '\n  sorry\n\n'
        solution += signature + f'\n  exact TrivialAlignment.{name} {args}'.rstrip() + '\n\n'
    challenge += 'end TrivialAlignmentChallenge\n'
    solution += 'end TrivialAlignmentChallenge\n'
    config = {
        'challenge_module': 'TrivialAlignment.Challenge',
        'solution_module': 'TrivialAlignment.Solution',
        'theorem_names': [f'TrivialAlignmentChallenge.{t[1]}' for t in TARGETS],
        'definition_names': [],
        'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
        'enable_nanoda': True,
    }
    directory = ROOT / 'palomar/TrivialAlignment'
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
