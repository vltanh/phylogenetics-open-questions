#!/usr/bin/env python3
"""Create independent Challenge definitions and exactly matching target headers."""
from pathlib import Path
import json
import re

LEAN = Path(__file__).resolve().parents[1]
defs = (LEAN / 'QuotaConsensus/Defs.lean').read_text()
sharp = (LEAN / 'QuotaConsensus/Sharp.lean').read_text()
targets = [
    ('universal_iff', '''{p q : ℚ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    Universal p q ↔ (1 / 2 ≤ p ∧ 2 / 3 ≤ q ∧ p ≤ q)''',
     'QuotaConsensus.universal_iff hp0 hq0 hp1 hq1'),
    ('consensus_compatible', '''{α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hpq : p ≤ q) (hp1 : p < 1) (hq1 : q < 1) :
    Compatible (consensus P w p q)''',
     'QuotaConsensus.consensus_compatible hw hP hp hq hpq hp1 hq1'),
    ('canonical_repairs', '''{α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {P : ι → System α} {w : ι → ℚ}
    (hw : Weights w) (hP : ∀ i, Compatible (P i))
    {p q : ℚ} (hp : (1 : ℚ) / 2 ≤ p) (hq : (2 : ℚ) / 3 ≤ q)
    (hp1 : p < 1) (hq1 : q < 1) :
    let F := consensus P w p q
    Compatible (complete F) ∧ Compatible (prune F) ∧
    F ⊆ complete F ∧ prune F ⊆ F ∧
    (∀ G, Compatible G → F ⊆ G → complete F ⊆ G) ∧
    (∀ G, Compatible G → G ⊆ F → G ⊆ prune F)''',
     'QuotaConsensus.canonical_repairs hw hP hp hq hp1 hq1'),
    ('published_lemma_counterexample', ''':
    ¬Compatible (consensus distinctProfile quarters (3 / 4) (2 / 3))''',
     'QuotaConsensus.published_lemma_counterexample'),
    ('distinctProfile_ok', ': ∀ i, Compatible (distinctProfile i)',
     'QuotaConsensus.distinctProfile_ok'),
    ('distinctProfile_injective', ': Function.Injective distinctProfile',
     'QuotaConsensus.distinctProfile_injective'),
    ('quarters_ok', ': Weights quarters', 'QuotaConsensus.quarters_ok'),
]

# Full literal definitions, including the independent four-ballot counterexample.
literal_names = ['base', 'ta', 'tb', 'ra', 'rb', 'rc', 'dep', 'depOther',
                 'depCluster', 'treeA', 'treeB', 'omitA', 'omitB', 'omitC',
                 'dependency', 'dependencyCluster', 'dependencyOther',
                 'distinctProfile', 'quarters']
literal_defs = []
for name in literal_names:
    pattern = rf'^def {re.escape(name)}\b.*?(?=\n(?:def |theorem |end )|\Z)'
    m = re.search(pattern, sharp, re.S | re.M)
    if not m:
        raise ValueError(name)
    literal_defs.append(m.group(0).rstrip())
definitions = defs[defs.index('namespace QuotaConsensus'):]
definitions = definitions.replace('\nend QuotaConsensus\n', '\n')
definitions += '\nopen Finset\n\n' + '\n\n'.join(literal_defs) + '\n\nend QuotaConsensus\n'
challenge = 'module\n\npublic import Mathlib\n\n@[expose] public section\n\n' + definitions
challenge += '\nnamespace QuotaConsensusChallenge\nopen QuotaConsensus\n\n'
solution = 'module\n\npublic import QuotaConsensus.Sharp\n\n@[expose] public section\n\n'
solution += 'namespace QuotaConsensusChallenge\nopen QuotaConsensus\n\n'
for name, statement, proof in targets:
    header = f'theorem {name} {statement} := by\n'
    challenge += header + '  sorry\n\n'
    solution += header + '  exact ' + proof + '\n\n'
challenge += 'end QuotaConsensusChallenge\n'
solution += 'end QuotaConsensusChallenge\n'
out = LEAN / 'palomar/QuotaConsensus'
(out/'Challenge.lean').write_text(challenge)
(out/'Solution.lean').write_text(solution)
(out/'comparator.json').write_text(json.dumps({
    'challenge_module': 'QuotaConsensus.Challenge',
    'solution_module': 'QuotaConsensus.Solution',
    'theorem_names': ['QuotaConsensusChallenge.' + name for name, _, _ in targets],
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}, indent=2) + '\n')
audit = 'module\n\npublic import QuotaConsensus.Sharp\n\n'
audit += '\n'.join('#print axioms QuotaConsensus.'+name for name,_,_ in targets) + '\n'
(LEAN/'scripts/Audit.lean').write_text(audit)
print(f'Synchronized {len(targets)} targets and independent literal definitions.')
