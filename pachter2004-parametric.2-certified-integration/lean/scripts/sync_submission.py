#!/usr/bin/env python3
"""Generate independent definitions and literal target signatures; no Lean execution."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]
TARGETS = [
    ('Model', 'exponent_bounds', 'i j k'),
    ('Model', 'exponent_degree', 'i j'),
    ('Model', 'replacement_monomial', 'p i j'),
    ('Model', 'joint_nonnegative', 'E p hp h y'),
    ('Model', 'joint_normalized', 'E p'),
    ('Model', 'baseline_score', 'E p'),
    ('Model', 'rival_score', 'E p e'),
    ('Model', 'map_iff_order', 'E p hp'),
    ('Model', 'posterior_positive', 'E p hp h'),
    ('Model', 'posterior_normalized', 'E p hp'),
    ('Model', 'posterior_map_iff', 'E p hp'),
    ('Model', 'tropical_cone_iff', 'E w'),
    ('Ranks', 'extends_iff_strict', 'E hirr σ'),
    ('Ranks', 'map_iff_rank', 'E p hp σ hrank'),
    ('Ranks', 'map_mass_formula', 'μ E p rank huniform hp hrank'),
    ('Ranks', 'scaled_map_mass', 'μ E p rank huniform hp hrank'),
    ('Ranks', 'extension_count_le_factorial', 'E'),
    ('Ranks', 'chain_count', 'n'),
    ('Ranks', 'chain_map_mass', 'μ p rank huniform hp hrank'),
    ('Ranks', 'hit_probability_bound', 'a ha ha1 N'),
    ('Ranks', 'same_mass_under_uniform_ranks', 'μ₁ μ₂ E p₁ p₂ rank₁ rank₂ hu₁ hu₂ hp₁ hp₂ hr₁ hr₂'),
]


def declaration(module, name):
    text = (ROOT/'CertifiedIntegration'/f'{module}.lean').read_text()
    start = text.index('theorem '+name+' ')
    end = text.index(' := by', start)
    return text[start:end]


definitions = (ROOT/'CertifiedIntegration/Defs.lean').read_text()
definitions = definitions.replace('namespace CertifiedIntegration', 'namespace CertifiedIntegrationChallenge')
definitions = definitions.replace('end CertifiedIntegration', 'end CertifiedIntegrationChallenge')
definitions = definitions.rsplit('end CertifiedIntegrationChallenge', 1)[0]
challenge = definitions + '\n'
solution = definitions.replace('import Mathlib', 'import CertifiedIntegration.Ranks') + '\n'
for module, name, args in TARGETS:
    signature = declaration(module, name)
    challenge += signature + ' := by\n  sorry\n\n'
    solution += signature + ' := by\n  exact CertifiedIntegration.' + name + ' ' + args + '\n\n'
challenge += 'end CertifiedIntegrationChallenge\n'
solution += 'end CertifiedIntegrationChallenge\n'
folder = ROOT/'palomar/CertifiedIntegration'
(folder/'Challenge.lean').write_text(challenge)
(folder/'Solution.lean').write_text(solution)
config = {
    'challenge_module': 'CertifiedIntegration.Challenge',
    'solution_module': 'CertifiedIntegration.Solution',
    'theorem_names': ['CertifiedIntegrationChallenge.'+name for _, name, _ in TARGETS],
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}
(folder/'comparator.json').write_text(json.dumps(config, indent=2)+'\n')
audit = 'import CertifiedIntegration.Ranks\n\n'
audit += ''.join('#print axioms CertifiedIntegration.'+name+'\n' for _, name, _ in TARGETS)
(ROOT/'scripts/Audit.lean').write_text(audit)
print(f'Synchronized {len(TARGETS)} independent Challenge/Solution targets.')
