#!/usr/bin/env python3
"""Create independent Challenge definitions and exactly matching target headers."""
from pathlib import Path
import json
import sys

LEAN = Path(__file__).resolve().parents[1]
defs = (LEAN / 'QuotaConsensus/Defs.lean').read_text()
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

definitions = defs[defs.index('namespace QuotaConsensus'):]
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
config = json.dumps({
    'challenge_module': 'QuotaConsensus.Challenge',
    'solution_module': 'QuotaConsensus.Solution',
    'theorem_names': ['QuotaConsensusChallenge.' + name for name, _, _ in targets],
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}, indent=2) + '\n'
audit = """module

public meta import Lean.Elab.Command
import all QuotaConsensus.Defs
import all QuotaConsensus.Core
import all QuotaConsensus.Repair
import all QuotaConsensus.Sharp
import all QuotaConsensus.Solution

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`QuotaConsensus).isPrefixOf m && m != `QuotaConsensus.Challenge then
      for c in d.constNames do
        for ax in (← liftCoreM <| Lean.collectAxioms c) do
          unless ax ∈ allowed do throwError m!"{c} depends on {ax}"
        checked := checked + 1
  unless checked > 0 do throwError "No package declarations found"
  logInfo m!"Audited {checked} declarations in the library and its Solution."
"""
files = {out / 'Challenge.lean': challenge, out / 'Solution.lean': solution,
         out / 'comparator.json': config, LEAN / 'scripts/Audit.lean': audit}
for path, content in files.items():
    if '--check' in sys.argv:
        assert path.read_text() == content, f'Source interface drift: {path}'
    else:
        path.write_text(content)
print('The shared definitions and target statements match.')
