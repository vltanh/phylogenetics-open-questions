"""Recreate or check the independent Challenge and matching Solution signatures."""
from pathlib import Path
import argparse
import json
import re

root = Path(__file__).resolve().parents[1] / 'lean'
out = root / 'palomar' / 'ArityThreshold'
defs = (root / 'ArityThreshold/Defs.lean').read_text()
results = (root / 'ArityThreshold/Results.lean').read_text()
body = results.split('namespace ArityThreshold\n', 1)[1]
challenge = defs + '\nnamespace ArityThresholdChallenge\nopen ArityThreshold\n' + body.replace(
    'end ArityThreshold\n', 'end ArityThresholdChallenge\n')
solution = results.replace('public import ArityThreshold.Defs', 'public import ArityThreshold.Results').replace(
    'namespace ArityThreshold\n', 'namespace ArityThresholdChallenge\nopen ArityThreshold\n').replace(
    'end ArityThreshold\n', 'end ArityThresholdChallenge\n')
args = ('A B ha hb e f he hf shared hs agrees', 'k hk', 'e f he hf shared hs')
names = re.findall(r'^theorem (\w+)', results, re.M)
for name, binders in zip(names, args, strict=True):
    solution = solution.replace('  sorry', '  exact ArityThreshold.' + name + ' ' + binders, 1)
config = {'challenge_module': 'ArityThreshold.Challenge', 'solution_module': 'ArityThreshold.Solution',
          'theorem_names': ['ArityThresholdChallenge.' + name for name in names],
          'definition_names': [], 'permitted_axioms': ['propext','Quot.sound','Classical.choice'],
          'enable_nanoda': True}
files = {'Challenge.lean': challenge, 'Solution.lean': solution,
         'comparator.json': json.dumps(config, indent=2) + '\n'}
parser = argparse.ArgumentParser()
parser.add_argument('--check', action='store_true')
ns = parser.parse_args()
for name, value in files.items():
    path = out / name
    if ns.check:
        assert path.read_text() == value, name
    else:
        path.write_text(value)
print('Three independent Challenge targets and corresponding Solution signatures synchronized.')
