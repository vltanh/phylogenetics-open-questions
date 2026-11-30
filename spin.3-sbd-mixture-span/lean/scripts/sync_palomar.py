#!/usr/bin/env python3
"""Generate or check an independent Challenge and matching Solution from canonical sources.

The Challenge imports Mathlib only. Definitions have their exact canonical names and
bodies; no theorem implementation or proof-module import enters its environment.
The Solution reuses canonical proofs. --check is a byte comparison, not Lean checking.
"""
import argparse
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BASE = ROOT / 'SBDSpan'
OUT = ROOT / 'palomar/SBDSpan'
EXTRA_DEFS = [
 ('Stationary', 'radius'), ('Stationary', 'rootContrast'),
 ('Main', 'SignedStarMixture'),
 ('Binary', 'uniformBinary'), ('Binary', 'flipPattern'), ('Binary', 'FlipInvariant'),
 ('Variable', 'AcrossMarginals'), ('Variable', 'variableStarSet'),
 ('Variable', 'variableStarSpan'), ('Variable', 'SignedVariableMixture'),
 ('Nonsingular', 'nonsingularStarSet'), ('Nonsingular', 'nonsingularStarSpan'),
 ('Nonsingular', 'SignedNonsingularStarMixture'), ('Nonsingular', 'nonsingularVariableStarSet'),
 ('Nonsingular', 'nonsingularVariableStarSpan'), ('Nonsingular', 'SignedNonsingularVariableMixture'),
]
TARGETS = [
 ('Main', 'mem_starSpan_iff', 'π hπ hs a ha p', 'Theorem 1, linear span'),
 ('Main', 'signedStarMixture_iff', 'π hπ hs a ha p', 'Theorem 1, affine span'),
 ('Main', 'largeAlphabet_signedStarMixture_iff', 'π hπ hs hk p', 'Theorem 1, at least three states'),
 ('Main', 'linear_rule_complete', 'π hπ hs a ha L', 'Theorem 1, complete linear rules'),
 ('Binary', 'binary_nonuniform_signedStarMixture_iff', 'π hπ hs hne p', 'Theorem 1, nonuniform binary (known case)'),
 ('FiniteTensor', 'tensor_centered_expansion', 'π p', 'Lemma 2, unconditional expansion'),
 ('FiniteTensor', 'centeredInteraction_empty', 'π p', 'Lemma 2, empty interaction'),
 ('FiniteTensor', 'centeredInteraction_singleton', 'π p i y', 'Lemma 2, singleton interaction'),
 ('FiniteTensor', 'commonMarginals_decomposition', 'π p hp', 'Lemma 2, deletion of singleton terms'),
 ('Stationary', 'perturb_good', 'π u v hπ hs hu hv hub hvb S', 'Lemma 3, positive stationary witnesses'),
 ('FiniteDifference', 'finite_difference', 'π u v ε S', 'Lemma 3, finite-difference identity'),
 ('FiniteDifference', 'monomial_mem_of_moment', 'π u v hπ hs hu hv hub hvb S hm', 'Lemma 3, generated interaction'),
 ('Stationary', 'rootContrast_mean', 'π hs a', 'Lemma 4, centered contrast'),
 ('Stationary', 'rootContrast_abs', 'π hπ hs a r', 'Lemma 4, bounded contrast'),
 ('Stationary', 'rootContrast_moment', 'π hs a j', 'Lemma 4, exact moment'),
 ('Stationary', 'rootContrast_moment_pos', 'π hs a ha0 ha j hj', 'Lemma 4, every order at least two'),
 ('Binary', 'binary_mem_starSpan_iff', 'p', 'Theorem 5, uniform binary linear span (known case)'),
 ('Binary', 'binary_signedStarMixture_iff', 'p', 'Theorem 5, uniform binary affine span (known case)'),
 ('Variable', 'mem_variableSpan_iff', 'p', 'Theorem 6, variable composition linear span'),
 ('Variable', 'signedVariableMixture_iff', 'p', 'Theorem 6, variable composition affine span'),
 ('Nonsingular', 'nonsingularStarSpan_eq', 'π', 'Lemma 12, fixed-composition nonsingular span'),
 ('Nonsingular', 'signedNonsingularStarMixture_iff', 'π hπ hs a ha p', 'Lemma 12, nonsingular affine hull'),
 ('Nonsingular', 'binary_signedNonsingularStarMixture_iff', 'p', 'Lemma 12, nonsingular known binary exception'),
 ('Nonsingular', 'nonsingularVariableStarSpan_eq', '', 'Lemma 12, variable-composition nonsingular span'),
 ('Nonsingular', 'signedNonsingularVariableMixture_iff', 'p', 'Lemma 12, variable-composition nonsingular affine hull'),
]
VARS = 'variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]\n'

def source(module):
    return (BASE / (module + '.lean')).read_text()

def definition(module, name):
    m = re.search(r'^def ' + re.escape(name) + r'\b[\s\S]*?(?=\n\n)', source(module), re.M)
    if not m:
        raise ValueError((module, name))
    body = m.group(0)
    if ':= by' in body or ' where' in body:
        raise ValueError('Challenge definition unexpectedly uses a proof: ' + name)
    return body + '\n'

def header(module, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b[\s\S]*? := by', source(module), re.M)
    if not m:
        raise ValueError((module, name))
    return m.group(0)

def generated():
    core = source('Defs').split('namespace SBDSpan\n', 1)[1].rsplit('end SBDSpan', 1)[0].strip()
    defs = 'namespace SBDSpan\n\n' + core + '\n\n' + '\n'.join(definition(*p) for p in EXTRA_DEFS) + '\nend SBDSpan\n'
    intro = 'noncomputable section\nopen scoped BigOperators\n'
    chal = 'import Mathlib\n\n/-! Independent Palomar challenge. Intentional holes occur only in its targets. -/\n' + intro
    chal += '\n-- BEGIN SHARED DEFINITIONS\n' + defs + '-- END SHARED DEFINITIONS\n\n'
    sol = 'import SBDSpan.Nonsingular\n\n/-! Matching solutions; no import of the Challenge. Source-reviewed and uncompiled. -/\n' + intro + '\n'
    section = 'namespace SBDSpanChallenge\nopen SBDSpan\n' + VARS + '\n'
    chal += section
    sol += section
    for module, name, args, label in TARGETS:
        h = '/-- ' + label + '. -/\n' + header(module, name) + '\n'
        chal += h + '  sorry\n\n'
        sol += h + ('  exact SBDSpan.' + name + ' ' + args).rstrip() + '\n\n'
    chal += 'end SBDSpanChallenge\n'
    sol += 'end SBDSpanChallenge\n'
    comparator = {
      'challenge_module': 'SBDSpan.Challenge',
      'solution_module': 'SBDSpan.Solution',
      'theorem_names': ['SBDSpanChallenge.' + row[1] for row in TARGETS],
      'definition_names': [],
      'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
      'enable_nanoda': True,
    }
    return {
      OUT/'Challenge.lean': chal,
      OUT/'Solution.lean': sol,
      OUT/'comparator.json': json.dumps(comparator, indent=2) + '\n',
    }

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    for path, expected in generated().items():
        if args.check:
            assert path.read_text() == expected, str(path) + ' is stale'
        else:
            path.write_text(expected)
    print(('Checked' if args.check else 'Generated') + f' independent definitions and {len(TARGETS)} identical target signatures.')

if __name__ == '__main__':
    main()
