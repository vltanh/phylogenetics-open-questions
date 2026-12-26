#!/usr/bin/env python3
"""Generate an independent Challenge and exact-header Solution from reviewed sources."""
from pathlib import Path
import json
import re

root = Path(__file__).resolve().parents[1]
source = (root / 'QuartetEvidence/Main.lean').read_text()
defs = (root / 'QuartetEvidence/Defs.lean').read_text()
shared = defs.split('-- BEGIN SHARED DEFINITIONS\n', 1)[1].split('-- END SHARED DEFINITIONS')[0]
arguments = {
'multiplier_average': 'p label b i j',
'multiplier_nonneg': 'b hb i j z hij',
'beta_bet_bounds': 'a b',
'beta_predictive_factors': 'a b',
'pair_capital_zero': '',
'pair_capital_left': 'a b',
'pair_capital_right': 'a b',
'beta_strategy_bounds': 'label axis use h',
'beta_wealth_counts': 'label axis use h',
'stopped_capital_le': 'p hp stop w hstep n h',
'axis_step': 'p hs label axis bet hn h',
'cut_nonneg': 'label bet hb h',
'stopped_cut_evalue': 'p hp hs stop label bet hn n',
'hit_capital_bound': 'p hp event w hw hstep c hc hcross n h',
'cut_crossing_bound': 'p hp hs label bet hb hn δ hδ event hevent n',
'familywise_crossing_bound': 'p hp hs nulls label bet hb hn δ hδ event hevent n',
'fdp_bound': 'nulls rejected m hm α hα e he hsc',
 'threshold_selfconsistent': 'all α hα e he k hk',
 'stopped_fdr': 'p hp hs stop nulls m hm α hα label bet hb hn rejected hsc n',
 'stopped_fdr_level': 'p hp hs stop nulls m hm hcard α hα label bet hb hn rejected hsc n',
 'universal_one_locus_iff': 'g',
 'current_locus_selection_bias': 'b hb',
}
headers = {}
for match in re.finditer(r'^theorem (\w+)', source, re.M):
    name = match.group(1)
    end = source.index(':= by', match.start())
    headers[name] = source[match.start():end].rstrip()
assert set(headers) == set(arguments)
prelude = '\nnoncomputable section\nopen scoped BigOperators\n'
challenge = 'import Mathlib\n' + prelude + '\n-- BEGIN SHARED DEFINITIONS\n' + shared + '-- END SHARED DEFINITIONS\n'
challenge += '\nnamespace QuartetEvidenceChallenge\nopen QuartetEvidence\n\n'
solution = 'import QuartetEvidence.Main\n' + prelude + '\nnamespace QuartetEvidenceChallenge\nopen QuartetEvidence\n\n'
for name, head in headers.items():
    challenge += head + ' := by\n  sorry\n\n'
    solution += head + ' := by\n  exact QuartetEvidence.' + name + (' ' + arguments[name] if arguments[name] else '') + '\n\n'
challenge += 'end QuartetEvidenceChallenge\n'
solution += 'end QuartetEvidenceChallenge\n'
palomar = root / 'palomar/QuartetEvidence'
(palomar/'Challenge.lean').write_text(challenge)
(palomar/'Solution.lean').write_text(solution)
(palomar/'comparator.json').write_text(json.dumps({
    'challenge_module': 'QuartetEvidence.Challenge',
    'solution_module': 'QuartetEvidence.Solution',
    'theorem_names': ['QuartetEvidenceChallenge.' + name for name in headers],
    'definition_names': [],
    'permitted_axioms': ['propext', 'Quot.sound', 'Classical.choice'],
    'enable_nanoda': True,
}, indent=2) + '\n')
(root/'scripts/Audit.lean').write_text('import QuartetEvidence.Main\nimport QuartetEvidence.Solution\n\n' + '\n'.join(
    '#print axioms QuartetEvidenceChallenge.'+name for name in headers) + '\n')
print(f'Generated {len(headers)} exactly matching Challenge/Solution statements.')
